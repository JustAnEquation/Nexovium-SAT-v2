# Nexovium-SAT v2.0-research — Tri-Paradigm Certifying ISO C99 SAT Solver

[![License: MIT](https://img.shields.io/badge/License-MIT-teal.svg)](LICENSE)
[![Standard: ISO C99](https://img.shields.io/badge/Standard-ISO%20C99-blue.svg)](src/nexovium_sat_v2.c)
[![Dependencies: Zero](https://img.shields.io/badge/Dependencies-Zero-brightgreen.svg)](src/nexovium_sat_v2.c)
[![Verification: 25/25 Passed](https://img.shields.io/badge/Verification-25%2F25%20Passed-success.svg)](scripts/test_suite.py)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25542920.svg)](https://doi.org/10.5281/zenodo.25542920)

**Author:** Abdessamad S. *(Student at ENSK)*

**Nexovium-SAT v2.0-research** is a standalone, zero-dependency **ISO C99** certifying SAT solver that unifies **three mathematically orthogonal proof systems** in one native binary, paired with an independent pure-Python certificate verifier:

1. **Layer A — Certifying Affine $\mathbb{F}_2$ Linear Algebra** (`CERT_TYPE F2_LINEAR`):
   Extracts all locally implied affine hyperplanes in $\mathbb{F}_2^1$, $\mathbb{F}_2^2$, and **all 14 affine hyperplanes in $\mathbb{F}_2^3$** (covering all **30** non-UNSAT weight-3 parity masks, including the 8 five-clause masks where $\mathbb{F}_2$ strictly dominates 1-SAT + 2-SAT resolution), then runs provenance-tracked bitset Gaussian elimination.
2. **Layer B — Certifying Tseitin-Sum + Level-0 RUP Wave + AMO-Clique Cutting Planes** (`CERT_TYPE CP_CARD`):
   Linearly contracts Tseitin auxiliary splitting chains ($+y_i - y_i = 0$), runs a bounded $O(\Delta\text{trail})$ Level-0 RUP failed-literal closure, extracts maximal At-Most-One (AMO) cliques from the binary mutual-exclusion graph, and detects cardinality contradictions ($m$ disjoint ALOs covered by $k < m$ AMO cliques, proving $m \le k$).
3. **Layer C — Hybrid Lookahead + Tarjan 2-SAT SCC + 1-UIP CDCL Engine** (`CERT_TYPE RUP_DRAT`):
   Retains Nexovium-SAT's full hybrid search (256-Families, 16-Families, Tarjan SCC, Hybrid Garden, Multi-Layer BFS stratification, Union-Find island isolation, Selective Lookahead with `POL_SURVIVAL`, Early Guided 2-SAT closer, and glue-capped 1-UIP CDCL).

> **Scientific Scope & Honesty:** This release advances **certifying multi-paradigm SAT solving** and empirically illustrates fundamental **proof-complexity separations** (Resolution vs. $\mathbb{F}_2$ Linear Algebra vs. Cutting Planes vs. Proof-Complexity Lifting). It does **not** resolve $P$ vs $NP$; in fact, Section 7 of [`PAPER_AND_MATHEMATICAL_GUIDE.md`](PAPER_AND_MATHEMATICAL_GUIDE.md) explicitly demonstrates formulas (**non-Hamiltonian cubic Snarks** and **XOR-Lifted PHP**) that remain hard for all three layers simultaneously.

---

## Headline Verified Results (Native ISO C99 `-O3`, Single Core)

All SAT models are independently checked against the original DIMACS CNF, and all UNSAT verdicts are independently verified via [`scripts/tri_cert_checker.py`](scripts/tri_cert_checker.py) (**0 soundness mismatches, 0 verification failures**).

| Benchmark / Stress Family | `Nexovium v1.0.0` (Hybrid CDCL) | **`Nexovium v2.0` (C99 Tri-Paradigm)** | Speedup | Certifying Layer |
| :--- | :--- | :--- | ---: | :--- |
| `PHP_UNSAT` (`php_7_6..9_8`, avg) | `735.51 ms` (`7,338 BT`) | **`1.41 ms` (`0 BT`)** | **`522.2×`** | `LayerB_CuttingPlanes` |
| `Tseitin_3reg` (`v20..v32`, avg) | `35.42 ms` (`594 BT`) | **`1.30 ms` (`0 BT`)** | **`27.2×`** | `LayerA_F2_Gaussian` |
| `GCP_Coloring` (8 instances, avg) | `24.11 ms` (`27.0 BT`) | **`16.69 ms` (`26.1 BT`)** | **`1.44×`** | `LayerC_Hybrid_CDCL` |
| **`php_50_49`** (`2,450` vars, `60,075` clauses) | TIMEOUT *(exponential in CDCL)* | **`78.85 ms` (`0 BT`)** | **> 1,000×** | `LayerB_CuttingPlanes` |
| **`tseitin_v500_u`** (`750` vars, `2,000` clauses) | TIMEOUT *(exponential in CDCL)* | **`3.99 ms` (`0 BT`)** | **> 1,000×** | `LayerA_F2_Gaussian` |
| **`ham_K9_11_even`** (3-SAT Ham. Cycle, `1,080` vars) | `2,992.32 ms` (`22,353 BT`) | **`20.04 ms` (`0 BT`)** | **`149.3×`** | `LayerB_CuttingPlanes` |
| **`ham_K12_14_even`** (3-SAT Ham. Cycle, `1,872` vars) | TIMEOUT (`>3,121 ms`) | **`39.76 ms` (`0 BT`)** | **> 78×** | `LayerB_CuttingPlanes` |
| **`ham_K7_8_odd`** (3-SAT Ham. Cycle, `585` vars) | `392.94 ms` (`6,092 BT`) | **`7.22 ms` (`0 BT`)** | **`54.5×`** | `LayerB_CuttingPlanes` |
| `SATLIB uf200..uuf250` (40 random 3-SAT) | Exact baseline BT preserved | Same BT *(~4.5× faster than CaDiCaL)* | **1.00×** | `LayerC_Hybrid_CDCL` |
| `Flower Snark J_5` ($N=20$, non-Ham. cubic Snark) | — | **`3,721 ms` (`17,957 BT`)** | *Frontier* | `LayerC_Hybrid_CDCL` |

---

## Quick Start (100% Standalone — Zero External Dependencies)

### 1. Compile
```bash
# Linux / macOS / MSYS2
make

# Windows (auto-detects GCC in PATH or C:\msys64\ucrt64\bin, Clang, or TCC)
build.bat
```

### 2. Run the 25-Case Closure & Tri-Paradigm Certification Suite
```bash
python scripts/test_suite.py
```

### 3. Solve a CNF and Independently Verify its Mathematical Certificate
```bash
# Tri-Paradigm certifying mode (emits F2_LINEAR, CP_CARD, or RUP_DRAT)
./bin/nexovium_sat_v2 problem.cnf --cert cert.ncrt --no-live
python scripts/tri_cert_checker.py problem.cnf cert.ncrt

# Strict RUP-only DRAT mode (disables Layer A & B for pure DRAT checkers)
./bin/nexovium_sat_v2 problem.cnf --proof proof.drat --no-live
python scripts/proof_checker.py problem.cnf proof.drat
```

### 4. Reproduce the Core Theorems & Stress-Wall Results
```bash
python scripts/reproduce_results.py
```

---

## Contents of This Standalone Package

- [`PAPER_AND_MATHEMATICAL_GUIDE.md`](PAPER_AND_MATHEMATICAL_GUIDE.md) — Complete English monograph explaining all theorems, proofs, algorithms, Hamiltonian Cycle discoveries, and the $P$ vs $NP$ proof-complexity landscape.
- [`src/nexovium_sat_v2.c`](src/nexovium_sat_v2.c) & [`src/tri_paradigm_l0.h`](src/tri_paradigm_l0.h) — Zero-dependency ISO C99 source code (`-Wall -Wextra -Wpedantic` clean).
- [`bin/nexovium_sat_v2.exe`](bin/nexovium_sat_v2.exe) — Precompiled Windows x86_64 binary (`GCC 16.2.0 -O3`).
- [`scripts/tri_cert_checker.py`](scripts/tri_cert_checker.py) & [`scripts/proof_checker.py`](scripts/proof_checker.py) — Independent pure-Python certificate verifiers.
- [`scripts/test_suite.py`](scripts/test_suite.py) & [`scripts/reproduce_results.py`](scripts/reproduce_results.py) — Automated 25-case test suite and reproducibility runner.
- [`results/BENCHMARK_SUMMARY.md`](results/BENCHMARK_SUMMARY.md) & `results/*.csv`, `results/*.json` — Full verified experimental data.



---

## Author Contribution & AI Assistance Statement

In the interest of full academic transparency:

- **Original Mathematical Concept & Direction (`Abdessamad S.`, Student at ENSK):** Conceived the foundational pen-and-paper ideas behind Nexovium-SAT—specifically **Layer-0 structural preprocessing**, the **3-SAT and 2-SAT family classifications**, and the **structural graph/tree reduction framework** linking 3-SAT and 2-SAT—and defined the research goals of this project (investigating algebraic/logical formulations of 3-SAT, Hamiltonian Cycle $\to$ 3-SAT reductions, and empirical boundaries related to $P$ vs $NP$).
- **AI-Assisted Implementation & Drafting:** The `v2.0-research` ISO C99 extensions (Layer A $\mathbb{F}_2$ Gaussian elimination, Layer B Tseitin-sum & AMO-clique Cutting Planes), the Python certificate verifiers and benchmark scripts, and the English drafting of `PAPER_AND_MATHEMATICAL_GUIDE.md` were developed with substantial assistance from an AI coding and research assistant under the author's direction.
- **Independent Verification:** No empirical or mathematical claim in this repository relies on unverified AI output—every SAT assignment is checked directly against the original DIMACS clauses, every UNSAT proof (`F2_LINEAR`, `CP_CARD`, and `RUP_DRAT`) is verified by standalone checkers (`scripts/tri_cert_checker.py`, `scripts/proof_checker.py`), and all 256-family counts and benchmarks are deterministically reproducible via `scripts/reproduce_results.py`.
