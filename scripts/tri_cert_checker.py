#!/usr/bin/env python3
"""
tri_cert_checker.py - Standalone Independent Tri-Paradigm UNSAT Certificate Verifier
for Nexovium-SAT v2.0-research (Zero External Dependencies).

Verifies all three UNSAT certificate formats emitted by `nexovium_sat_v2 --cert <file.ncrt>`:
  1. CERT_TYPE F2_LINEAR :
       Exhaustively verifies over the local truth table (<= 3 vars) that each listed
       affine equation is semantically implied by its listed original 1-based CNF clauses,
       then XORs all listed equations to verify 0 = 1 (mod 2).
  2. CERT_TYPE CP_CARD :
       Independently verifies every listed RUP unit via sequential unit propagation,
       checks every ALO inequality as the exact positive linear sum of its listed original
       CNF clauses (canceling auxiliary Tseitin variables), checks every AMO clique pairwise
       against reduced negative binary clauses, and verifies multiplicity cover with m > k.
  3. CERT_TYPE RUP_DRAT :
       Delegates to the bundled pure-Python RUP-only verifier (`scripts/proof_checker.py`).

Usage:
  python scripts/tri_cert_checker.py problem.cnf cert.ncrt
"""

import argparse
import sys
import tempfile
import time
from collections import defaultdict, deque
from pathlib import Path
from typing import Dict, List, Set, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))
import proof_checker as rup_mod  # noqa: E402


def _build_occ(clauses: List[List[int]]):
    pos: Dict[int, List[int]] = defaultdict(list)
    neg: Dict[int, List[int]] = defaultdict(list)
    for cid, cl in enumerate(clauses):
        for l in cl:
            if l > 0:
                pos[l].append(cid)
            else:
                neg[-l].append(cid)
    return pos, neg


def _up(clauses: List[List[int]], fixed: Dict[int, bool], extra: int = 0, occ=None) -> Tuple[bool, Dict[int, bool]]:
    pos, neg = occ if occ is not None else _build_occ(clauses)
    q = deque()
    if extra != 0:
        val = dict(fixed)
        v0 = abs(extra)
        w0 = extra > 0
        if v0 in val:
            return (val[v0] != w0), val
        q.append(extra)
    else:
        val = {}
        for v, b in fixed.items():
            q.append(v if b else -v)
        for cl in clauses:
            if len(cl) == 0:
                return True, val
            if len(cl) == 1:
                q.append(cl[0])
    while q:
        lit = q.popleft()
        v = abs(lit)
        want = lit > 0
        prev = val.get(v)
        if prev is not None:
            if prev != want:
                return True, val
            continue
        val[v] = want
        fl = neg.get(v, ()) if want else pos.get(v, ())
        for cid in fl:
            cl = clauses[cid]
            uc = 0
            ul = 0
            sat = False
            for u in cl:
                uv = val.get(abs(u))
                if uv is None:
                    uc += 1
                    ul = u
                    if uc >= 2:
                        break
                elif (u > 0 and uv) or (u < 0 and not uv):
                    sat = True
                    break
            if sat or uc >= 2:
                continue
            if uc == 0:
                return True, val
            q.append(ul)
    return False, val


def verify_f2_cert(orig_clauses: List[List[int]], lines: List[str]) -> Tuple[bool, str]:
    tot_mask = 0
    tot_rhs = 0
    eq_cnt = 0
    used_cids: Set[int] = set()

    for ln in lines[1:]:
        s = ln.strip()
        if not s or s.startswith("NUM_EQS") or not s.startswith("EQ "):
            continue
        left, right = s[3:].split("|")
        ltoks = [int(x) for x in left.split()]
        rtoks = [int(x) for x in right.split()]
        rhs = ltoks[0] & 1
        nv = ltoks[1]
        evars = ltoks[2 : 2 + nv]
        nc = rtoks[0]
        cids = rtoks[1 : 1 + nc]
        if len(evars) != nv or len(cids) != nc:
            return False, f"Malformed EQ line: {s}"

        supp = []
        vset = set(evars)
        for cid in cids:
            if cid < 1 or cid > len(orig_clauses):
                return False, f"Invalid 1-based clause ID {cid}"
            used_cids.add(cid)
            cl = orig_clauses[cid - 1]
            supp.append(cl)
            for l in cl:
                vset.add(abs(l))

        vlist = sorted(vset)
        if len(vlist) > 4:
            return False, f"Scope too large ({len(vlist)} vars) in EQ: {s}"

        vm = 0
        for v in evars:
            vm ^= (1 << v)
        for bits in range(1 << len(vlist)):
            asgn = {vlist[k]: ((bits >> k) & 1) for k in range(len(vlist))}
            sat_all = True
            for cl in supp:
                if not any((asgn[abs(l)] == 1 if l > 0 else asgn[abs(l)] == 0) for l in cl):
                    sat_all = False
                    break
            if sat_all:
                lhs = 0
                for v in evars:
                    lhs ^= asgn[v]
                if lhs != rhs:
                    return False, f"EQ not semantically implied by clauses {cids}: {s}"

        tot_mask ^= vm
        tot_rhs ^= rhs
        eq_cnt += 1

    if eq_cnt == 0:
        return False, "Empty F2_LINEAR certificate"
    if tot_mask == 0 and tot_rhs == 1:
        return True, f"VALID F2_LINEAR CERT ({eq_cnt} eqs, {len(used_cids)} orig clauses -> 0 = 1 mod 2)"
    return False, f"XOR sum failed to yield 0 = 1 (rem_mask={tot_mask}, rhs={tot_rhs})"


def verify_cp_cert(orig_clauses: List[List[int]], lines: List[str]) -> Tuple[bool, str]:
    rup_units: List[int] = []
    alos: List[Tuple[List[int], List[int]]] = []
    amos: List[List[int]] = []

    for ln in lines[1:]:
        s = ln.strip()
        if not s or s.startswith(("NUM_ALO", "NUM_AMO")):
            continue
        if s.startswith("RUP_UNITS"):
            toks = [int(x) for x in s.split()[1:]]
            rup_units = toks[1 : 1 + toks[0]]
        elif s.startswith("ALO "):
            left, right = s[4:].split("|")
            ltoks = [int(x) for x in left.split()]
            rtoks = [int(x) for x in right.split()]
            alos.append((ltoks[1 : 1 + ltoks[0]], rtoks[1 : 1 + rtoks[0]]))
        elif s.startswith("AMO "):
            toks = [int(x) for x in s.split()[1:]]
            amos.append(toks[1 : 1 + toks[0]])

    occ = _build_occ(orig_clauses)
    confl0, fixed = _up(orig_clauses, {}, 0, occ=occ)
    if confl0:
        return True, "VALID CP_CARD CERT (Direct Level-0 UP UNSAT)"

    for u in rup_units:
        c_neg, _ = _up(orig_clauses, fixed, -u, occ=occ)
        if not c_neg:
            return False, f"RUP unit {u} failed independent UP check"
        c_pos, fixed = _up(orig_clauses, fixed, u, occ=occ)
        if c_pos:
            return True, f"VALID CP_CARD CERT (RUP-Unit Refutation via {len(rup_units)} RUP units)"

    bin_pairs: Set[Tuple[int, int]] = set()
    for cl in orig_clauses:
        rem = []
        sat = False
        for l in cl:
            v = abs(l)
            if v in fixed:
                if (l > 0 and fixed[v]) or (l < 0 and not fixed[v]):
                    sat = True
                    break
            else:
                rem.append(l)
        if not sat and len(rem) == 2:
            a, b = rem[0], rem[1]
            bin_pairs.add((a, b) if a < b else (b, a))

    alo_mult: Dict[int, int] = defaultdict(int)
    for lits, cids in alos:
        coeff: Dict[int, int] = defaultdict(int)
        rhs = 0
        for cid in cids:
            if cid < 1 or cid > len(orig_clauses):
                return False, f"Invalid clause ID {cid}"
            rhs += 1
            for l in orig_clauses[cid - 1]:
                v = abs(l)
                if v in fixed:
                    if (l > 0 and fixed[v]) or (l < 0 and not fixed[v]):
                        rhs -= 1
                else:
                    if l > 0:
                        coeff[v] += 1
                    else:
                        coeff[v] -= 1
                        rhs -= 1
        exp_c: Dict[int, int] = defaultdict(int)
        exp_r = 1
        for l in lits:
            v = abs(l)
            if v in fixed:
                return False, f"ALO literal {l} unexpectedly fixed"
            if l > 0:
                exp_c[v] += 1
            else:
                exp_c[v] -= 1
                exp_r -= 1
        if {v: c for v, c in coeff.items() if c != 0} != dict(exp_c) or rhs < exp_r:
            return False, f"ALO linear sum check failed for {lits} from {cids}"
        for l in lits:
            alo_mult[l] += 1

    amo_mult: Dict[int, int] = defaultdict(int)
    for q in amos:
        if len(set(q)) != len(q):
            return False, "Duplicate literal in AMO clique"
        for i in range(len(q)):
            for j in range(i + 1, len(q)):
                a, b = -q[i], -q[j]
                if ((a, b) if a < b else (b, a)) not in bin_pairs:
                    return False, f"Missing binary exclusion ({a} v {b}) for AMO clique"
        for l in q:
            amo_mult[l] += 1

    m, k = len(alos), len(amos)
    if m <= k:
        return False, f"No cardinality contradiction: m={m} <= k={k}"
    for l, need in alo_mult.items():
        if amo_mult.get(l, 0) < need:
            return False, f"Literal {l} under-covered ({amo_mult.get(l, 0)} < {need})"

    return True, f"VALID CP_CARD CERT ({m} ALO >= {m} vs {k} AMO <= {k}, {len(rup_units)} RUP units)"


def verify_tri_cert(cnf_path: Path, cert_path: Path) -> Dict[str, object]:
    t0 = time.perf_counter()
    _, orig_clauses = rup_mod.parse_cnf(cnf_path)
    lines = cert_path.read_text(encoding="utf-8", errors="ignore").splitlines()
    if not lines:
        return {"valid": False, "cert_type": "EMPTY", "detail": "Empty certificate file", "ms": 0.0}

    hdr = lines[0].strip()
    if hdr == "CERT_TYPE F2_LINEAR":
        ok, det = verify_f2_cert(orig_clauses, lines)
        return {"valid": ok, "cert_type": "F2_LINEAR", "detail": det, "ms": (time.perf_counter() - t0) * 1000.0}
    if hdr == "CERT_TYPE CP_CARD":
        ok, det = verify_cp_cert(orig_clauses, lines)
        return {"valid": ok, "cert_type": "CP_CARD", "detail": det, "ms": (time.perf_counter() - t0) * 1000.0}
    if hdr == "CERT_TYPE RUP_DRAT":
        with tempfile.TemporaryDirectory(prefix="tri_rup_") as td:
            tmp = Path(td) / "proof.drat"
            tmp.write_text("\n".join(lines[1:]) + "\n", encoding="utf-8")
            res = rup_mod.verify_proof(cnf_path, tmp)
        det = (
            f"VALID RUP_DRAT CERT ({res['total_steps']} steps, core={len(res['core_indices'])})"
            if res["valid"]
            else str(res["error"])
        )
        return {"valid": res["valid"], "cert_type": "RUP_DRAT", "detail": det, "ms": (time.perf_counter() - t0) * 1000.0}

    return {"valid": False, "cert_type": "UNKNOWN", "detail": f"Unknown header: {hdr}", "ms": (time.perf_counter() - t0) * 1000.0}


def main():
    parser = argparse.ArgumentParser(description="Standalone Tri-Paradigm Certificate Verifier for Nexovium-SAT v2")
    parser.add_argument("cnf", type=str, help="Path to DIMACS .cnf file")
    parser.add_argument("cert", type=str, help="Path to .ncrt certificate file")
    args = parser.parse_args()

    res = verify_tri_cert(Path(args.cnf), Path(args.cert))
    print(f"[{res['cert_type']}] {'PASS' if res['valid'] else 'FAIL'} ({res['ms']:.2f} ms) -> {res['detail']}")
    sys.exit(0 if res["valid"] else 2)


if __name__ == "__main__":
    main()
