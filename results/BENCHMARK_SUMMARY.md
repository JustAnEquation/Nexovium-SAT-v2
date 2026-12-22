# Verified Benchmark Summary — Nexovium-SAT v2.0-research (ISO C99)

- **Compiler:** `GCC 16.2.0 (MSYS2 UCRT64)` with `-O3 -march=native -std=c99 -Wall -Wextra -Wpedantic` (**0 warnings**)
- **Verification Standard:** 100% independent SAT model verification against original DIMACS clauses; 100% independent UNSAT certification via `scripts/tri_cert_checker.py` (`F2_LINEAR` / `CP_CARD` / `RUP_DRAT`) and `scripts/proof_checker.py` (`RUP-only`).
- **Closure Test Suite:** **25 / 25 PASSED** (`scripts/test_suite.py`).

---

## 1. Standard + Combinatorial Suite (66 Instances — `suite1_standard_66.csv`)

Head-to-head on single core (`0 soundness mismatches`, `0 verification failures`). Note: `v1.0.0` was timed without proof I/O (`--compact --no-report`), whereas `v2.0` was timed **including** full `--cert` file emission on disk.

| Benchmark Group | N | `v1.0.0` Avg ms (Avg BT) | **`v2.0 C99` Avg ms (Avg BT)** | Speedup | Dominant Layer |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `PHP_UNSAT` (`7..9`) | 3 | `735.51 ms` (`7,338.0`) | **`1.41 ms` (`0.0`)** | **`522.22×`** | `LayerB_CuttingPlanes` |
| `Tseitin_3reg` (`v20..v32`) | 8 | `35.42 ms` (`594.0`) | **`1.30 ms` (`0.0`)** | **`27.23×`** | `LayerA_F2_Gaussian` |
| `GCP_Coloring` | 8 | `24.11 ms` (`27.0`) | **`16.69 ms` (`26.1`)** | **`1.44×`** | `LayerC_Hybrid_CDCL` |
| `NQueens_SAT` (`16..40`) | 4 | `120.44 ms` (`116.8`) | `176.55 ms` (`116.8`) | `0.68×` | `LayerC_Hybrid_CDCL` |
| `Sudoku_9x9` | 3 | `13.59 ms` (`3.0`) | `27.10 ms` (`3.0`) | `0.50×` | `LayerC_Hybrid_CDCL` |
| `SATLIB_uf200-860` | 10 | `116.91 ms` (`363.6`) | `133.79 ms` (`363.6`) | `0.87×` *(exact BT)* | `LayerC_Hybrid_CDCL` |
| `SATLIB_uuf200-860` | 10 | `207.25 ms` (`705.8`) | `228.60 ms` (`705.8`) | `0.91×` *(exact BT)* | `LayerC_Hybrid_CDCL` |
| `SATLIB_uf250-1065` | 10 | `381.76 ms` (`1,031.0`) | `446.24 ms` (`1,031.0`) | `0.86×` *(exact BT)* | `LayerC_Hybrid_CDCL` |
| `SATLIB_uuf250-1065` | 10 | `2,103.97 ms` (`5,364.4`) | `2,277.42 ms` (`5,364.4`) | `0.92×` *(exact BT)* | `LayerC_Hybrid_CDCL` |

---

## 2. Beyond-CDCL Stress Wall (`suite2_stress_wall.csv`)

Every `v2.0` result solved with **`0` backtracks** and **independently certified (`ver = 1`)**.

| Instance | Vars / Clauses | `v1.0.0` (3s cap) | **`v2.0 C99`** | Speedup | Certificate Type |
| :--- | ---: | :--- | :--- | ---: | :--- |
| `php_15_14` | 210 / 1,485 | TIMEOUT (`51,450 BT`) | **`2.39 ms` (`0 BT`)** | **`>1,258×`** | `CP_CARD` (15 vs 14) |
| `php_25_24` | 600 / 7,225 | TIMEOUT (`19,108 BT`) | **`15.02 ms` (`0 BT`)** | **`>200×`** | `CP_CARD` (25 vs 24) |
| `php_50_49` | 2,450 / 60,075 | TIMEOUT (`9,041 BT`) | **`78.85 ms` (`0 BT`)** | **`>39×`** *(exp)* | `CP_CARD` (50 vs 49) |
| `tseitin_v100_u` | 150 / 400 | TIMEOUT (`60,793 BT`) | **`1.47 ms` (`0 BT`)** | **`>2,035×`** | `F2_LINEAR` (100 eqs) |
| `tseitin_v300_u` | 450 / 1,200 | TIMEOUT (`44,564 BT`) | **`2.58 ms` (`0 BT`)** | **`>1,163×`** | `F2_LINEAR` (300 eqs) |
| `tseitin_v500_u` | 750 / 2,000 | TIMEOUT (`36,558 BT`) | **`3.99 ms` (`0 BT`)** | **`>752×`** *(exp)* | `F2_LINEAR` (500 eqs) |
| `ham_K7_9_even` | 672 / 6,113 | `104.34 ms` (`1,072 BT`) | **`8.03 ms` (`0 BT`)** | **`13.0×`** | `CP_CARD` (7 vs 6 + 99 RUP) |
| `ham_K9_11_even` | 1,080 / 11,961 | `2,992.32 ms` (`22,353 BT`) | **`20.04 ms` (`0 BT`)** | **`149.3×`** | `CP_CARD` (9 vs 8 + 163 RUP) |
| `ham_K12_14_even` | 1,872 / 26,313 | TIMEOUT (`12,920 BT`) | **`39.76 ms` (`0 BT`)** | **`>78×`** *(exp)* | `CP_CARD` (12 vs 11 + 289 RUP) |
| `ham_K7_8_odd` | 585 / 5,011 | `392.94 ms` (`6,092 BT`) | **`7.22 ms` (`0 BT`)** | **`54.5×`** | `CP_CARD` (RUP-unit wave) |
| `ham_K10_11_odd` | 1,197 / 13,819 | `200.32 ms` (`1,013 BT`) | **`16.99 ms` (`0 BT`)** | **`11.8×`** | `CP_CARD` (RUP-unit wave) |

---

## 3. True $P$ vs $NP$ Frontier (`suite3_p_vs_np_frontier.csv`)

Instances where **both** Layer A ($\mathbb{F}_2$) and Layer B (Cutting Planes) are mathematically bypassed, illustrating genuine proof-complexity boundaries:

| Family | Instance | Vars / Clauses | `v2.0` Status | `v2.0` BT | `v2.0` Time | Layer & Certificate |
| :--- | :--- | ---: | :--- | ---: | ---: | :--- |
| Non-Ham. Cubic | `petersen_10` | 240 / 1,661 | `UNSAT` | 9 | `14.11 ms` | `LayerC` (`RUP_DRAT`, 183 steps ✓) |
| Non-Ham. Cubic | `tietze_12` | 360 / 2,977 | `UNSAT` | 45 | `25.83 ms` | `LayerC` (`RUP_DRAT`, 296 steps ✓) |
| Non-Ham. Snark | `flower_snark_J5` | 1,080 / 14,721 | `UNSAT` | 17,957 | `3,721.22 ms` | `LayerC` (`RUP_DRAT`, 18,305 steps) |
| XOR-Lifted PHP | `lifted_php_4_3` | 36 / 100 | `UNSAT` | 65 | `2.92 ms` | `LayerC` (`RUP_DRAT`, 148 steps, 100% core ✓) |
| XOR-Lifted PHP | `lifted_php_5_4` | 60 / 205 | `UNSAT` | 315 | `21.07 ms` | `LayerC` (`RUP_DRAT`, 768 steps, 100% core ✓) |
| XOR-Lifted PHP | `lifted_php_6_5` | 90 / 366 | `UNSAT` | 514 | `23.49 ms` | `LayerC` (`RUP_DRAT`, 893 steps, 100% core ✓) |
| XOR-Lifted PHP | `lifted_php_7_6` | 126 / 595 | `UNSAT` | 969 | `48.92 ms` | `LayerC` (`RUP_DRAT`, 1,744 steps, 100% core ✓) |
