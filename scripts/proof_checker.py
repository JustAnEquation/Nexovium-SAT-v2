#!/usr/bin/env python3
r"""
proof_checker.py - Independent RUP Proof Verifier (DRAT Format, RUP-Only) & Dependency-Based UNSAT Core Extractor for Nexovium-SAT

Recommended location:
    <project_root>/scripts/proof_checker.py

Scope & Limitations:
  - RUP-Only Verification: Verifies proofs formatted in DRAT syntax (clause additions
    and optional `d` clause deletions) where EVERY added clause has the Reverse Unit
    Propagation (RUP) property. General RAT (Resolution Asymmetric Tautology) steps
    are NOT implemented; proofs containing non-RUP RAT additions will be rejected.
  - Dependency-Based (RUP-Derived) UNSAT Core: Pass 2 traces unit-propagation
    antecedents backward from the final empty-clause conflict to extract a valid
    unsatisfiable subset of the original CNF clauses. Because this is dependency
    tracing rather than an iterative MUS minimization pass, the extracted core is
    NOT guaranteed to be a Minimal Unsatisfiable Subset (MUS).

Usage:
  1) Verify an existing RUP proof (DRAT format) and extract a dependency-based UNSAT core:
       python scripts\proof_checker.py problem.cnf proof.drat
       python scripts\proof_checker.py problem.cnf proof.drat --core-out unsat_core.cnf

  2) One-command mode (runs nexovium_sat.exe with --proof, verifies UNSAT, prints UNSAT core):
       python scripts\proof_checker.py --run nexovium_sat.exe problem.cnf --core-out unsat_core.cnf
"""

import argparse
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def parse_cnf(path: Path):
    """Returns (n_vars, list_of_clauses) preserving 1-based clause indices."""
    n_vars = 0
    clauses = []
    cur = []
    with path.open("r", encoding="utf-8", errors="ignore") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("%"):
                break
            if s.startswith("p"):
                parts = s.split()
                if len(parts) >= 3 and parts[1].lower() == "cnf":
                    try:
                        n_vars = max(n_vars, int(parts[2]))
                    except ValueError:
                        pass
                continue
            stop_inline = False
            for tok in s.split():
                if tok.startswith("%"):
                    stop_inline = True
                    break
                try:
                    val = int(tok)
                except ValueError:
                    continue
                if val == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    n_vars = max(n_vars, abs(val))
                    cur.append(val)
            if stop_inline:
                break
    if cur:
        clauses.append(cur)
    return n_vars, clauses


def parse_drat(path: Path):
    """Returns list of ('a'|'d', list_of_lits) entries."""
    steps = []
    with path.open("r", encoding="utf-8", errors="ignore") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            kind = "a"
            if toks[0] == "d":
                kind = "d"
                toks = toks[1:]
            lits = []
            for t in toks:
                v = int(t)
                if v == 0:
                    steps.append((kind, lits))
                    lits = []
                else:
                    lits.append(v)
            if lits:
                steps.append((kind, lits))
    return steps


class RUPChecker:
    """Fast pure-Python 2-Watched-Literals RUP checker with backward core extraction."""

    def __init__(self, n_vars: int):
        self.n_vars = n_vars
        self.clauses = []          # list of mutable lit lists (deduped)
        self.orig_map = []         # original 1-based CNF index, or -1 for proof clause
        self.alive = []            # bool
        self.unit_cids = []        # cids of len == 1
        self.empty_cid = -1
        # Watches indexed by internal lit: l = (v << 1) | (1 if d < 0 else 0)
        self.watches = [[] for _ in range(2 * (n_vars + 2))]
        self.val = [0] * (2 * (n_vars + 2))     # 0=unassigned, 1=true, -1=false
        self.reason = [-1] * (n_vars + 2)       # cid that propagated var (or -1 if assumed)
        self.deps = {}                          # derived cid -> set/list of antecedent cids

    @staticmethod
    def d2l(d: int) -> int:
        return (d << 1) if d > 0 else (((-d) << 1) | 1)

    def _ensure_var(self, v: int):
        if v > self.n_vars:
            need = 2 * (v + 2)
            self.watches.extend([] for _ in range(need - len(self.watches)))
            self.val.extend([0] * (need - len(self.val)))
            self.reason.extend([-1] * (v + 2 - len(self.reason)))
            self.n_vars = v

    def add_clause(self, dimacs_lits: list, orig_idx: int = -1) -> int:
        # Deduplicate & skip tautologies
        seen = set()
        lits = []
        for d in dimacs_lits:
            self._ensure_var(abs(d))
            l = self.d2l(d)
            if (l ^ 1) in seen:
                return -2  # Tautology (always valid)
            if l not in seen:
                seen.add(l)
                lits.append(l)

        cid = len(self.clauses)
        self.clauses.append(lits)
        self.orig_map.append(orig_idx)
        self.alive.append(True)

        if len(lits) == 0:
            if self.empty_cid == -1:
                self.empty_cid = cid
        elif len(lits) == 1:
            self.unit_cids.append(cid)
        else:
            self.watches[lits[0]].append(cid)
            self.watches[lits[1]].append(cid)
        return cid

    def _propagate(self, trail: list, qhead: int):
        val = self.val
        watches = self.watches
        clauses = self.clauses
        alive = self.alive
        reason = self.reason

        while qhead < len(trail):
            p = trail[qhead]
            qhead += 1
            fl = p ^ 1
            wl = watches[fl]
            i = 0
            j = 0
            nw = len(wl)
            while i < nw:
                cid = wl[i]
                i += 1
                if not alive[cid]:
                    continue
                c = clauses[cid]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fv = val[first]
                if fv == 1:
                    wl[j] = cid
                    j += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    if val[c[k]] != -1:
                        c[1], c[k] = c[k], c[1]
                        watches[c[1]].append(cid)
                        found = True
                        break
                if found:
                    continue
                wl[j] = cid
                j += 1
                if fv == -1:
                    while i < nw:
                        wl[j] = wl[i]
                        j += 1
                        i += 1
                    del wl[j:]
                    return cid
                val[first] = 1
                val[first ^ 1] = -1
                reason[first >> 1] = cid
                trail.append(first)
            del wl[j:]
        return -1

    def check_rup(self, dimacs_lits: list):
        """
        Checks if `dimacs_lits` is RUP under current alive clauses.
        Returns (is_valid: bool, used_cids: list[int]).
        """
        if self.empty_cid != -1:
            return True, [self.empty_cid]

        seen = set()
        assump = []
        for d in dimacs_lits:
            self._ensure_var(abs(d))
            l = self.d2l(d)
            if (l ^ 1) in seen:
                return True, []  # Tautology is trivially valid
            if l not in seen:
                seen.add(l)
                assump.append(l)

        val = self.val
        reason = self.reason
        trail = []
        confl_cid = -1
        direct_unit_conflict = None

        # 1) Assume negation of every literal in candidate clause
        for l in assump:
            nl = l ^ 1
            if val[nl] == 0:
                val[nl] = 1
                val[l] = -1
                reason[nl >> 1] = -1
                trail.append(nl)

        # 2) Enqueue all active unit clauses
        for ucid in self.unit_cids:
            if not self.alive[ucid]:
                continue
            u = self.clauses[ucid][0]
            uv = val[u]
            if uv == -1:
                confl_cid = ucid
                direct_unit_conflict = u >> 1
                break
            if uv == 0:
                val[u] = 1
                val[u ^ 1] = -1
                reason[u >> 1] = ucid
                trail.append(u)

        # 3) Unit propagation via 2WL
        if confl_cid == -1:
            confl_cid = self._propagate(trail, 0)

        # 4) Collect exact antecedent clause IDs involved in the conflict (backward BFS on trail)
        used = []
        if confl_cid != -1:
            used_set = set()
            var_q = []
            var_seen = set()

            def mark_clause(cid_m: int):
                if cid_m not in used_set:
                    used_set.add(cid_m)
                    used.append(cid_m)
                for lit in self.clauses[cid_m]:
                    vv = lit >> 1
                    if vv not in var_seen and reason[vv] != -1:
                        var_seen.add(vv)
                        var_q.append(vv)

            mark_clause(confl_cid)
            if direct_unit_conflict is not None and reason[direct_unit_conflict] != -1:
                if direct_unit_conflict not in var_seen:
                    var_seen.add(direct_unit_conflict)
                    var_q.append(direct_unit_conflict)

            qi = 0
            while qi < len(var_q):
                vv = var_q[qi]
                qi += 1
                rcid = reason[vv]
                if rcid != -1:
                    mark_clause(rcid)

        # 5) Cleanly unwind temporary assignments
        for lit in trail:
            val[lit] = 0
            val[lit ^ 1] = 0
            reason[lit >> 1] = -1

        return (confl_cid != -1), used

    def extract_unsat_core(self, final_deps: list):
        """Backward reachability from final empty-clause dependencies to original CNF clauses."""
        visited = set()
        stack = list(final_deps)
        core_orig_indices = set()
        used_proof_steps = 0

        while stack:
            cid = stack.pop()
            if cid in visited:
                continue
            visited.add(cid)
            oidx = self.orig_map[cid]
            if oidx >= 0:
                core_orig_indices.add(oidx)
            else:
                used_proof_steps += 1
                for dep in self.deps.get(cid, ()):
                    if dep not in visited:
                        stack.append(dep)

        return sorted(core_orig_indices), used_proof_steps


def verify_proof(cnf_path: Path, drat_path: Path):
    t0 = time.perf_counter()
    n_vars, orig_clauses = parse_cnf(cnf_path)
    steps = parse_drat(drat_path)

    checker = RUPChecker(n_vars)
    for idx, cl in enumerate(orig_clauses, 1):
        checker.add_clause(cl, orig_idx=idx)

    # Note: Even if the original CNF already contains an empty clause (checker.empty_cid != -1),
    # we still require the proof file to explicitly derive the empty clause (0) below.

    # Build lookup map only if deletions exist
    clause_hash = {}
    has_deletes = any(k == "d" for k, _ in steps)
    if has_deletes:
        for cid, lits in enumerate(checker.clauses):
            key = frozenset(lits)
            clause_hash.setdefault(key, []).append(cid)

    derived_empty = False
    final_deps = []
    add_steps = 0

    for step_idx, (kind, lits) in enumerate(steps, 1):
        if kind == "d":
            key = frozenset(checker.d2l(d) for d in lits)
            bucket = clause_hash.get(key)
            if bucket:
                dcid = bucket.pop()
                checker.alive[dcid] = False
            continue

        add_steps += 1
        ok, used = checker.check_rup(lits)
        if not ok:
            return {
                "valid": False,
                "error": f"RUP check FAILED at proof step #{step_idx}: {lits}",
                "n_vars": n_vars,
                "n_orig": len(orig_clauses),
                "total_steps": add_steps,
                "used_steps": 0,
                "core_indices": [],
                "orig_clauses": orig_clauses,
                "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
            }

        if len(lits) == 0:
            derived_empty = True
            final_deps = used
            break

        ncid = checker.add_clause(lits, orig_idx=-1)
        if ncid >= 0:
            checker.deps[ncid] = used
            if has_deletes:
                clause_hash.setdefault(frozenset(checker.clauses[ncid]), []).append(ncid)

    if not derived_empty:
        return {
            "valid": False,
            "error": "Proof ended without deriving the empty clause (0).",
            "n_vars": n_vars,
            "n_orig": len(orig_clauses),
            "total_steps": add_steps,
            "used_steps": 0,
            "core_indices": [],
            "orig_clauses": orig_clauses,
            "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
        }

    core_idxs, used_proof = checker.extract_unsat_core(final_deps)
    return {
        "valid": True,
        "error": None,
        "n_vars": n_vars,
        "n_orig": len(orig_clauses),
        "total_steps": add_steps,
        "used_steps": used_proof,
        "core_indices": core_idxs,
        "orig_clauses": orig_clauses,
        "elapsed_ms": (time.perf_counter() - t0) * 1000.0,
    }


def write_core_cnf(out_path: Path, n_vars: int, orig_clauses: list, core_indices: list, src_name: str):
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as f:
        f.write(f"c Dependency-Based (RUP-Derived) UNSAT Core extracted by Nexovium-SAT proof_checker.py from {src_name}\n")
        f.write(f"c Core size: {len(core_indices)} / {len(orig_clauses)} original clauses\n")
        f.write(f"p cnf {n_vars} {len(core_indices)}\n")
        for idx in core_indices:
            cl = orig_clauses[idx - 1]
            f.write(" ".join(str(x) for x in cl) + " 0\n")


def main():
    parser = argparse.ArgumentParser(description="Independent RUP Proof Verifier (DRAT format, RUP-only) & Dependency-Based UNSAT Core Extractor for Nexovium-SAT")
    parser.add_argument("cnf", type=str, help="Path to DIMACS .cnf file")
    parser.add_argument("proof", type=str, nargs="?", default=None, help="Path to .drat proof file (omit if using --run)")
    parser.add_argument("--run", type=str, default=None, help="Run nexovium_sat binary directly to generate proof then verify")
    parser.add_argument("--core-out", type=str, default=None, help="Optional output path to save extracted UNSAT Core .cnf")
    parser.add_argument("--show-core", type=int, default=20, help="Max UNSAT core clauses to print (default: 20)")
    args = parser.parse_args()

    cnf_path = Path(args.cnf)
    if not cnf_path.is_file():
        print(f"ERROR: CNF file not found: {cnf_path}")
        sys.exit(1)

    temp_dir = None
    if args.run:
        solver_path = Path(args.run).resolve()
        if not solver_path.is_file():
            print(f"ERROR: Solver not found: {solver_path}")
            sys.exit(1)
        if args.proof:
            proof_path = Path(args.proof)
        else:
            temp_dir = tempfile.TemporaryDirectory(prefix="nexovium_proof_")
            proof_path = Path(temp_dir.name) / "nexovium_proof.drat"
        cmd = [str(solver_path), str(cnf_path), "--proof", str(proof_path), "--no-report", "--no-live"]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        print(proc.stdout.strip())
        if proc.returncode != 0:
            print(proc.stderr.strip())
            sys.exit(proc.returncode)
        if not proof_path.is_file():
            print("Note: Solver did not report UNSAT (no proof file created).")
            if temp_dir:
                temp_dir.cleanup()
            sys.exit(0)
    else:
        if not args.proof:
            print("ERROR: Provide a <proof.drat> path or use --run <nexovium_sat.exe>.")
            sys.exit(1)
        proof_path = Path(args.proof)
        if not proof_path.is_file():
            print(f"ERROR: Proof file not found: {proof_path}")
            sys.exit(1)

    res = verify_proof(cnf_path, proof_path)

    print("=" * 76)
    print(f"NEXOVIUM-SAT INDEPENDENT RUP-ONLY VERIFIER (DRAT FORMAT) & UNSAT CORE REPORT")
    print("=" * 76)
    print(f"CNF File            : {cnf_path.name} (vars={res['n_vars']}, clauses={res['n_orig']})")
    print(f"Proof File          : {proof_path.name}")
    if not res["valid"]:
        print(f"VERDICT             : INVALID PROOF!")
        print(f"Error Detail        : {res['error']}")
        print(f"Check Time          : {res['elapsed_ms']:.2f} ms")
        if temp_dir:
            temp_dir.cleanup()
        sys.exit(2)

    core_idxs = res["core_indices"]
    core_vars = sorted({abs(l) for idx in core_idxs for l in res["orig_clauses"][idx - 1]})
    pct_cl = (len(core_idxs) * 100.0 / res["n_orig"]) if res["n_orig"] > 0 else 0.0
    pct_v = (len(core_vars) * 100.0 / res["n_vars"]) if res["n_vars"] > 0 else 0.0

    print(f"VERDICT             : VALID UNSAT PROOF (RUP-Only Verified)")
    print(f"Proof Steps         : {res['total_steps']} emitted | {res['used_steps']} active in trimmed core proof")
    print(f"Dep. UNSAT Core     : {len(core_idxs)} / {res['n_orig']} original clauses ({pct_cl:.1f}%)")
    print(f"UNSAT Core Vars     : {len(core_vars)} / {res['n_vars']} variables ({pct_v:.1f}%)")
    print(f"Verification Time   : {res['elapsed_ms']:.2f} ms")

    if args.show_core > 0 and core_idxs:
        show_n = min(len(core_idxs), args.show_core)
        print("-" * 76)
        print(f"DEPENDENCY-BASED UNSAT CORE CLAUSES (showing {show_n} of {len(core_idxs)}, 1-based original clause ID):")
        for idx in core_idxs[:show_n]:
            cl = res["orig_clauses"][idx - 1]
            expr = " v ".join(str(x) for x in cl) if cl else "<EMPTY>"
            print(f"  C#{idx:<5d}: ({expr})")
        if len(core_idxs) > show_n:
            print(f"  ... ({len(core_idxs) - show_n} more core clauses; use --core-out to export all)")

    if args.core_out:
        out_p = Path(args.core_out)
        write_core_cnf(out_p, res["n_vars"], res["orig_clauses"], core_idxs, cnf_path.name)
        print("-" * 76)
        print(f"Saved UNSAT Core CNF to: {out_p}")

    print("=" * 76)
    if temp_dir:
        temp_dir.cleanup()


if __name__ == "__main__":
    main()
