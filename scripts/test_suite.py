#!/usr/bin/env python3
"""
test_suite.py - 25-Case Closure, RUP Proof & Tri-Paradigm Certification Test Suite
for Nexovium-SAT v2.0-research (Zero External Dependencies).

Verifies:
  - Cases 01..20: Full RUP-only closure & regression suite (identical contract to v1.0.0:
    SAT independent model checking, UNSAT RUP-only DRAT checking via proof_checker.py,
    empty clauses, SATLIB '%' terminators, 256-Fam, Tarjan SCC, PHP core check, negative proof check).
  - Cases 21..25: Tri-Paradigm `--cert` mode verified independently via `tri_cert_checker.py`:
      * Case 21: Layer A (`F2_LINEAR`) on 3-regular Tseitin UNSAT (v=20)
      * Case 22: Layer A (`F2_LINEAR`) on 5-clause superset parity mask (0x6B/0x97)
      * Case 23: Layer B (`CP_CARD`) on Pigeonhole PHP(9,8) (0 BT)
      * Case 24: Layer B (`CP_CARD`) on Even Bipartite Hamiltonian 3-SAT K(6,8) (0 BT)
      * Case 25: Layer C (`RUP_DRAT`) on Petersen(10) Non-Hamiltonian 3-SAT

Usage:
  python scripts/test_suite.py
  python scripts/test_suite.py --solver bin/nexovium_sat_v2.exe
"""

import argparse
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))
import proof_checker as rup_mod  # noqa: E402
import tri_cert_checker as tri_mod  # noqa: E402


def verify_model_independent(cnf_text: str, model_map: dict):
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, encoding="utf-8") as tf:
        tf.write(cnf_text)
        tmp_p = Path(tf.name)
    try:
        _, clauses = rup_mod.parse_cnf(tmp_p)
    finally:
        tmp_p.unlink(missing_ok=True)
    for idx, cl in enumerate(clauses, 1):
        if len(cl) == 0:
            return False, f"Clause #{idx} is empty"
        if not any(((l > 0 and model_map.get(abs(l)) is True) or (l < 0 and model_map.get(abs(l)) is False)) for l in cl):
            return False, f"Clause #{idx} {cl} unsatisfied"
    return True, f"All {len(clauses)} clause(s) satisfied"


def parse_model_from_report(report_path: Path) -> dict:
    model = {}
    for line in report_path.read_text(encoding="utf-8", errors="ignore").splitlines():
        s = line.strip()
        if s.startswith("v ") or s == "v":
            for tok in s.split()[1:]:
                val = int(tok)
                if val == 0:
                    break
                model[abs(val)] = (val > 0)
    return model


def gen_php(pigeons: int, holes: int) -> str:
    def var(p, h): return p * holes + h + 1
    clauses = [[var(p, h) for h in range(holes)] for p in range(pigeons)]
    for h in range(holes):
        for p1 in range(pigeons):
            for p2 in range(p1 + 1, pigeons):
                clauses.append([-var(p1, h), -var(p2, h)])
    lines = [f"p cnf {pigeons * holes} {len(clauses)}"]
    lines.extend(" ".join(str(x) for x in cl) + " 0" for cl in clauses)
    return "\n".join(lines) + "\n"


def gen_det_3sat(n: int, m: int, seed: int) -> str:
    rng = random.Random(seed)
    lines = [f"p cnf {n} {m}"]
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        lits = [v if rng.random() < 0.5 else -v for v in vs]
        lines.append(f"{lits[0]} {lits[1]} {lits[2]} 0")
    return "\n".join(lines) + "\n"


def gen_tseitin_3reg_unsat(n_verts: int, seed: int, add_5th_clause: bool = False) -> str:
    rng = random.Random(seed)
    edges = []
    adj = [[] for _ in range(n_verts)]
    def add_e(u, v):
        eid = len(edges) + 1
        edges.append((u, v))
        adj[u].append(eid)
        adj[v].append(eid)
    for i in range(n_verts):
        add_e(i, (i + 1) % n_verts)
    perm = list(range(n_verts))
    rng.shuffle(perm)
    for i in range(0, n_verts, 2):
        add_e(perm[i], perm[i + 1])
    rhs = [rng.choice([0, 1]) for _ in range(n_verts)]
    if sum(rhs) % 2 == 0:
        rhs[-1] ^= 1
    clauses = []
    for v in range(n_verts):
        a, b, c = adj[v]
        r = rhs[v]
        for sa in (0, 1):
            for sb in (0, 1):
                for sc in (0, 1):
                    if (sa ^ sb ^ sc) != r:
                        clauses.append([-a if sa else a, -b if sb else b, -c if sc else c])
        if add_5th_clause and v % 2 == 0:
            # Add a 5th clause on this triple (turning mask 0x69/0x96 into a 5-clause superset!)
            sa, sb, sc = (0, 0, r)
            clauses.append([-a if sa else a, -b if sb else b, -c if sc else c])
    lines = [f"p cnf {len(edges)} {len(clauses)}"]
    lines.extend(" ".join(str(x) for x in cl) + " 0" for cl in clauses)
    return "\n".join(lines) + "\n"


def gen_ham_atmost3(n: int, edges: set) -> str:
    var_map = {}
    nv = 1
    for v in range(n):
        for p in range(n):
            var_map[(v, p)] = nv
            nv += 1
    raw = [[var_map[(0, 0)]]]
    for v in range(n):
        raw.append([var_map[(v, p)] for p in range(n)])
        for p in range(n):
            for q in range(p + 1, n):
                raw.append([-var_map[(v, p)], -var_map[(v, q)]])
    for p in range(n):
        raw.append([var_map[(v, p)] for v in range(n)])
        for u in range(n):
            for v in range(u + 1, n):
                raw.append([-var_map[(u, p)], -var_map[(v, p)]])
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            e = (u, v) if u < v else (v, u)
            if e not in edges:
                for p in range(n):
                    raw.append([-var_map[(u, p)], -var_map[(v, (p + 1) % n)]])
    out = []
    for cl in raw:
        k = len(cl)
        if k > 3:
            prev = None
            for i in range(k - 3):
                aux = nv
                nv += 1
                out.append([cl[0], cl[1], aux] if i == 0 else [-prev, cl[i + 1], aux])
                prev = aux
            out.append([-prev, cl[k - 2], cl[k - 1]])
        else:
            out.append(cl)
    lines = [f"p cnf {nv - 1} {len(out)}"]
    lines.extend(" ".join(str(x) for x in cl) + " 0" for cl in out)
    return "\n".join(lines) + "\n"


def run_rup_case(solver_path: Path, work_dir: Path, name: str, cnf_text: str, expected: str):
    cdir = work_dir / name
    cdir.mkdir(parents=True, exist_ok=True)
    cnf_p = cdir / f"{name}.cnf"
    cnf_p.write_text(cnf_text, encoding="utf-8")
    proof_p = cdir / f"{name}.drat"
    cmd = [str(solver_path), str(cnf_p), "--no-live"]
    if expected == "UNSAT":
        cmd.extend(["--proof", str(proof_p)])
    proc = subprocess.run(cmd, cwd=str(cdir), capture_output=True, text=True, timeout=30)
    if proc.returncode != 0:
        return False, f"Solver exited rc={proc.returncode}"
    m = re.search(r"Result\s*:\s*(\S+)", proc.stdout)
    verdict = m.group(1) if m else "UNKNOWN"
    if verdict != expected:
        return False, f"Expected {expected}, got {verdict}"
    if expected == "SAT":
        rep = cdir / f"{name}_nexovium_result.txt"
        ok, det = verify_model_independent(cnf_text, parse_model_from_report(rep))
        return ok, f"SAT + {det}"
    res = rup_mod.verify_proof(cnf_p, proof_p)
    return res["valid"], ("UNSAT + RUP verified" if res["valid"] else str(res["error"]))


def run_tri_cert_case(solver_path: Path, work_dir: Path, name: str, cnf_text: str, expected_cert: str, max_bt: int):
    cdir = work_dir / name
    cdir.mkdir(parents=True, exist_ok=True)
    cnf_p = cdir / f"{name}.cnf"
    cnf_p.write_text(cnf_text, encoding="utf-8")
    cert_p = cdir / f"{name}.ncrt"
    cmd = [str(solver_path), str(cnf_p), "--cert", str(cert_p), "--no-live", "--no-report"]
    proc = subprocess.run(cmd, cwd=str(cdir), capture_output=True, text=True, timeout=30)
    if proc.returncode != 0:
        return False, f"Solver exited rc={proc.returncode}"
    m_st = re.search(r"Result\s*:\s*(\S+)", proc.stdout)
    m_bt = re.search(r"Total Backtracks\s*:\s*(\d+)", proc.stdout)
    st = m_st.group(1) if m_st else "UNKNOWN"
    bt = int(m_bt.group(1)) if m_bt else -1
    if st != "UNSAT":
        return False, f"Expected UNSAT, got {st}"
    if max_bt >= 0 and bt > max_bt:
        return False, f"Expected BT <= {max_bt}, got BT={bt}"
    vres = tri_mod.verify_tri_cert(cnf_p, cert_p)
    if not vres["valid"]:
        return False, f"Cert verification FAILED: {vres['detail']}"
    if vres["cert_type"] != expected_cert:
        return False, f"Expected cert {expected_cert}, got {vres['cert_type']}"
    return True, f"UNSAT (BT={bt}) + {vres['detail']}"


def main():
    parser = argparse.ArgumentParser(description="Nexovium-SAT v2.0-research 25-Case Verification Suite")
    parser.add_argument("--solver", type=str, default=None, help="Path to nexovium_sat_v2 binary")
    args = parser.parse_args()

    root = SCRIPT_DIR.parent
    solver_path = Path(args.solver).resolve() if args.solver else (root / "bin" / ("nexovium_sat_v2.exe" if os.name == "nt" else "nexovium_sat_v2"))
    if not solver_path.is_file():
        print(f"ERROR: Solver binary not found: {solver_path}")
        sys.exit(1)

    rup_tests = [
        ("01_simple_sat", "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 1 0\n", "SAT"),
        ("02_simple_unsat", "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n", "UNSAT"),
        ("03a_empty_clause_0var", "p cnf 0 1\n0\n", "UNSAT"),
        ("03b_empty_clause_mixed", "p cnf 3 3\n1 2 0\n0\n-1 -2 3 0\n", "UNSAT"),
        ("03c_empty_clause_first", "p cnf 2 2\n0\n1 2 0\n", "UNSAT"),
        ("04a_unit_chain_sat", "p cnf 4 4\n1 0\n-1 2 0\n-2 3 0\n-3 -4 0\n", "SAT"),
        ("04b_unit_contradiction", "p cnf 2 3\n1 0\n2 0\n-1 0\n", "UNSAT"),
        ("05a_mixed_lengths_sat", "p cnf 6 7\n1 0\n-1 2 0\n-2 3 4 0\n-3 4 5 6 0\n-4 -5 6 2 1 0\n1 -2 3 -4 5 -6 0\n-1 -2 -3 -4 -5 -6 6 0\n", "SAT"),
        ("05b_mixed_lengths_unsat", "p cnf 5 9\n1 0\n-1 2 0\n-1 -2 3 0\n-1 -2 -3 4 0\n-1 -2 -3 -4 5 0\n-1 -2 -3 -4 -5 0\n2 3 4 5 0\n1 2 3 4 5 0\n-2 -3 4 5 0\n", "UNSAT"),
        ("06a_satlib_percent_zero", "p cnf 2 2\n1 2 0\n-1 2 0\n%\n0\n", "SAT"),
        ("06b_inline_percent_zero", "p cnf 2 1\n1 2 0 %\n0\n", "SAT"),
        ("06c_tautology_only", "p cnf 2 1\n1 -1 0\n", "SAT"),
        ("06d_zero_clauses", "p cnf 3 0\n", "SAT"),
        ("07a_fam256_unsat", "p cnf 3 8\n1 2 3 0\n1 2 -3 0\n1 -2 3 0\n1 -2 -3 0\n-1 2 3 0\n-1 2 -3 0\n-1 -2 3 0\n-1 -2 -3 0\n", "UNSAT"),
        ("07b_tarjan_scc_cycle_unsat", "p cnf 3 6\n-1 2 0\n-2 3 0\n-3 -1 0\n1 -2 0\n2 -3 0\n3 1 0\n", "UNSAT"),
        ("07c_scc_equiv_contraction_sat", "p cnf 5 7\n-1 2 0\n-2 3 0\n-3 1 0\n-3 4 0\n-4 5 0\n-5 -4 0\n1 4 5 0\n", "SAT"),
        ("07d_php_4_3_unsat", gen_php(4, 3), "UNSAT"),
        ("07e_search_3sat_sat", gen_det_3sat(50, 195, 1), "SAT"),
        ("07f_search_3sat_unsat", gen_det_3sat(50, 225, 1), "UNSAT"),
    ]

    k6_8_edges = {(i, 6 + j) for i in range(6) for j in range(8)}
    k7_8_edges = {(i, 7 + j) for i in range(7) for j in range(8)}
    pet_edges = set()
    for i in range(5):
        pet_edges.add(tuple(sorted((i, (i + 1) % 5))))
        pet_edges.add(tuple(sorted((5 + i, 5 + ((i + 2) % 5)))))
        pet_edges.add(tuple(sorted((i, 5 + i))))

    tri_tests = [
        ("21_tri_f2_tseitin_v20",       gen_tseitin_3reg_unsat(20, 42, False), "F2_LINEAR", 0),
        ("22_tri_f2_5clause_superset",  gen_tseitin_3reg_unsat(20, 43, True),  "F2_LINEAR", 0),
        ("23_tri_cp_php_9_8",           gen_php(9, 8),                         "CP_CARD",   0),
        ("24_tri_cp_ham_K6_8_even",     gen_ham_atmost3(14, k6_8_edges),       "CP_CARD",   0),
        ("25_tri_rup_petersen_10",      gen_ham_atmost3(10, pet_edges),        "RUP_DRAT",  50),
    ]

    print("=" * 88)
    print(f"NEXOVIUM-SAT v2.0-research 25-CASE VERIFICATION SUITE | Solver: {solver_path.name}")
    print("=" * 88)

    passed = failed = 0
    with tempfile.TemporaryDirectory(prefix="nex_v2_test_") as td:
        wdir = Path(td)
        for name, cnf_txt, exp in rup_tests:
            ok, msg = run_rup_case(solver_path, wdir, name, cnf_txt, exp)
            print(f"  [{'PASS' if ok else 'FAIL'}] {name:<32} -> {msg}")
            passed += int(ok)
            failed += int(not ok)

        # Case 20: Negative empty-proof rejection
        nc, nd = wdir / "neg.cnf", wdir / "neg.drat"
        nc.write_text("p cnf 0 1\n0\n", encoding="utf-8")
        nd.write_text("", encoding="utf-8")
        ok20 = not rup_mod.verify_proof(nc, nd)["valid"]
        print(f"  [{'PASS' if ok20 else 'FAIL'}] {'20_checker_rejects_empty_proof':<32} -> Rejected empty proof")
        passed += int(ok20)
        failed += int(not ok20)

        for name, cnf_txt, exp_cert, max_bt in tri_tests:
            ok, msg = run_tri_cert_case(solver_path, wdir, name, cnf_txt, exp_cert, max_bt)
            print(f"  [{'PASS' if ok else 'FAIL'}] {name:<32} -> {msg}")
            passed += int(ok)
            failed += int(not ok)

    print("=" * 88)
    print(f"TOTAL: {passed} PASSED, {failed} FAILED out of {passed + failed} tests.")
    print("=" * 88)
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
