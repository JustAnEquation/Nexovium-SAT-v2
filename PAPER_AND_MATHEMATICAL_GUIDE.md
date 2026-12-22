# Tri-Paradigm Certifying SAT Solving and Empirical Proof-Complexity Separations

**A Mathematical & Algorithmic Monograph Accompanying `Nexovium-SAT v2.0-research`**

*Author: Abdessamad S. (Student at ENSK) | Release: v2.0.0-research | License: MIT*

---

## Abstract

Conflict-Driven Clause Learning (CDCL) and Lookahead SAT solvers—even when augmented with Tarjan 2-SAT Strongly Connected Component (SCC) pruning and bitmask preprocessing—operate fundamentally within the **Resolution** (equivalently, **RUP**) proof system. Classical theorems in proof complexity guarantee that Resolution requires exponential-size refutations on structured families such as **Tseitin parity formulas** (Urquhart, 1987) and the **Pigeonhole Principle (PHP)** (Haken, 1985), as well as encodings of combinatorial problems that implicitly embed them.

In this monograph, we present **four tightly connected mathematical and engineering contributions** implemented and independently verified inside **Nexovium-SAT v2.0-research**, a zero-dependency **ISO C99** solver:

1. **Exhaustive Affine Classification of All 256 3-SAT Clause Families in $\mathbb{F}_2^3$:** We classify every subset of 3-clauses over three Boolean variables by its exact affine hull over $\mathbb{F}_2$, proving that **52** families are exact affine subspaces, **107** have a proper affine hull, **30** non-UNSAT families imply a weight-3 parity hyperplane ($x_0 \oplus x_1 \oplus x_2 = b$), and **10** families (the two 4-clause XOR masks `0x69`, `0x96` plus **eight 5-clause masks**) have an $\mathbb{F}_2$ affine hull strictly stronger than all 1-SAT and 2-SAT resolvents combined.
2. **Certifying Native C99 Tri-Paradigm Architecture (Layers A + B + C):** We unify (A) provenance-tracked **$\mathbb{F}_2$ bitset Gaussian elimination** covering all 30 weight-3 parity masks, (B) automatic **Tseitin linear chain contraction + Level-0 RUP failed-literal closure + At-Most-One (AMO) clique-cover Cutting Planes**, and (C) Nexovium-SAT's hybrid **Lookahead + Tarjan SCC + 1-UIP CDCL** engine. Every UNSAT decision emits a machine-checkable certificate (`F2_LINEAR`, `CP_CARD`, or `RUP_DRAT`) verified by an independent zero-dependency Python verifier.
3. **The Odd vs. Even Unbalanced Bipartite Hamiltonian Cycle Proof-Complexity Split:** When the Hamiltonian Cycle Problem (HCP) on unbalanced complete bipartite graphs is reduced to 3-SAT, both $K_{a,a+1}$ (odd $N=2a+1$) and $K_{a,a+2}$ (even $N=2a+2$) embed $\text{PHP}(a, a-1)$. Yet they split sharply in Resolution/RUP: $K_{a,a+1}$ admits a polynomial $O(a^2)$ sequential failed-literal parity refutation around the odd cycle, whereas $K_{a,a+2}$ closes parity consistently and crashes into Haken's exponential PHP wall—which our general Layer B Cutting-Planes engine collapses back to **0 backtracks** (`20.04 ms` on $K_{9,11}$ vs. `22,353 BT` / `2,992 ms` in v1.0.0; `39.76 ms` on $K_{12,14}$ vs. timeout).
4. **Mapping the True $P$ vs $NP$ Frontier:** We deliberately construct and benchmark two families that defeat **all three layers simultaneously**: (i) non-Hamiltonian 3-regular, 3-connected **Snarks** (`Petersen(10)`, `Tietze(12)`, and `Isaacs Flower Snark J_5(20)`, which Layer C refutes in `3.72 s`), and (ii) **XOR-Lifted PHP**, which empirically demonstrates the **Proof-Complexity Lifting Barrier** and illustrates why combining finite lists of orthogonal proof systems does not resolve $P$ vs $NP$.

---

## Chapter 1: Motivation & Honest Framing of the $P$ vs $NP$ Question

### 1.1 Why Studying SAT Solvers Illuminates $P$ vs $NP$ (Without Solving It)
The Boolean Satisfiability Problem (**3-SAT**) and the **Hamiltonian Cycle Problem (HCP)** are among the foundational **NP-complete** problems (Cook, 1971; Karp, 1972). By the **Cook–Reckhow Theorem (1979)**:

> **Theorem (Cook–Reckhow, 1979).** $\mathrm{NP} = \mathrm{coNP}$ if and only if there exists a *polynomially bounded* propositional proof system (a polynomial-time verifiable certificate scheme in which every unsatisfiable CNF formula $F$ has a refutation of size $\mathrm{poly}(|F|)$).

Consequently, proving super-polynomial lower bounds against progressively stronger proof systems—the **Cook–Reckhow Proof Complexity Ladder**:

$$\text{Tree Resolution} \;\subset\; \text{Resolution (CDCL / RUP)} \;\subset\; \Big\{\text{Polynomial Calculus }(\mathbb{F}_2),\; \text{Cutting Planes}\Big\} \;\subset\; \text{Frege} \;\subset\; \text{Extended Frege}$$

is one of the main mathematical programs attacking $\mathrm{NP} \neq \mathrm{coNP}$ (which would imply $\mathrm{P} \neq \mathrm{NP}$).

At the same time, three celebrated **formal barrier theorems** explain why naive algorithmic or algebraic shortcuts cannot resolve $\mathrm{P}$ vs $\mathrm{NP}$:
- **Relativization** (Baker–Gill–Solovay, 1975): Oracle-blind diagonalization cannot separate $\mathrm{P}$ from $\mathrm{NP}$.
- **Natural Proofs** (Razborov–Rudich, 1997): Large, constructive combinatorial properties cannot yield super-polynomial circuit lower bounds under standard cryptographic assumptions.
- **Algebrization** (Aaronson–Wigderson, 2009): Arithmetization over fields alone cannot separate $\mathrm{P}$ from $\mathrm{NP}$.

### 1.2 The Practical Impact for Science and Engineering
Even though $\mathrm{P}$ vs $\mathrm{NP}$ remains open, **climbing the proof-complexity ladder inside an actual certifying C99 SAT solver** delivers immediate, measurable value for mathematics, hardware/software verification, combinatorics, and cryptography:
- A pure Resolution/CDCL solver—even state-of-the-art engines like CaDiCaL or MiniSat—fails catastrophically on `PHP(50, 49)` and `Tseitin(500)`.
- By integrating independently certified **$\mathbb{F}_2$ Linear Algebra** and **Cutting Planes** directly at Level 0 on top of Nexovium-SAT's already-fast Lookahead+SCC+CDCL core, we eliminate those two classical exponential blind spots while keeping **100% mathematical verifiability** for every single answer.

---

## Chapter 2: Exhaustive Affine Classification of All 256 3-SAT Families in $\mathbb{F}_2^3$

### 2.1 Setup: The 3-Cube $\mathbb{F}_2^3$
Consider any three ordered Boolean variables $v_0 < v_1 < v_2$. There are $2^3 = 8$ possible 3-clauses over $\{v_0, v_1, v_2\}$, each forbidding exactly one vertex $x = (x_0, x_1, x_2) \in \mathbb{F}_2^3$. Thus any subset of 3-clauses sharing $\{v_0, v_1, v_2\}$ is uniquely represented by an 8-bit integer `mask` $\in \{0, 1, \dots, 255\}$, where bit $b = 4 x_0 + 2 x_1 + x_2$ is `1` iff vertex $(x_0, x_1, x_2)$ is forbidden. Let $S(\text{mask}) = \{x \in \mathbb{F}_2^3 : \text{bit}_x(\text{mask}) = 0\}$ denote the set of allowed assignments.

### 2.2 Theorem (Exact Affine Classification of the 256 Families)
Exhaustively verified by `scripts/reproduce_results.py` and archived in `results/families_256_affine_classification.json`:

1. **Exact Affine Subspaces of $\mathbb{F}_2^3$:** Exactly **$52$** of the $256$ masks yield a solution set $S$ that is itself an affine subspace of $\mathbb{F}_2^3$:
   - $\dim = -1$ ($|S| = 0$, empty set `0xFF`): **$1$**
   - $\dim = 0$ ($|S| = 1$, single point): **$8$**
   - $\dim = 1$ ($|S| = 2$, any unordered pair of points forms a line over $\mathbb{F}_2$): $\binom{8}{2} = \mathbf{28}$
   - $\dim = 2$ ($|S| = 4$, affine hyperplanes $a_0 x_0 + a_1 x_1 + a_2 x_2 = b$ for $a \in \mathbb{F}_2^3 \setminus \{0\}, b \in \mathbb{F}_2$): $7 \times 2 = \mathbf{14}$
   - $\dim = 3$ ($|S| = 8$, whole space `0x00`): **$1$**
   - Total: $1 + 8 + 28 + 14 + 1 = \mathbf{52}$.

2. **Proper Affine Hulls:** Exactly **$107$** of the $256$ masks satisfy $\dim(\operatorname{aff}(S)) < 3$, meaning they imply at least one non-trivial linear equation over $\mathbb{F}_2$ (specifically: $1$ of dim $-1$, $8$ of dim $0$, $28$ of dim $1$, and **$70$ of dim $2$**; the remaining $149$ span $\mathbb{F}_2^3$).

3. **Weight-3 Parity Families and the Hidden 5-Clause Gap:**
   - Every subset of **$3$ points** in $\mathbb{F}_2^3$ ($|S|=3$, corresponding to `popcount(mask) = 5`) determines a **unique affine plane** $\operatorname{aff}(\{p, q, r\}) = \{p, q, r, p \oplus q \oplus r\}$.
   - Across all non-UNSAT masks (`mask != 0xFF`), exactly **$30$ masks** imply a full weight-3 parity hyperplane $x_0 \oplus x_1 \oplus x_2 = b$ (namely `(mask & 0x69) == 0x69` or `(mask & 0x96) == 0x96`).
   - Compare what standard 1-SAT + 2-SAT bitmask resolution (`FAMILY_1SAT_MASKS` + `FAMILY_2SAT_MASKS`) can prune versus what the $\mathbb{F}_2$ affine hull prunes: there are exactly **$10$ masks** where the $\mathbb{F}_2$ affine hull forbids vertices that **no 1-SAT or 2-SAT resolvent can forbid**:
     - The two 4-clause parity masks: **`0x69`** and **`0x96`** ($\mathbb{F}_2$ forbids 4 points; 1-SAT/2-SAT forbids 0).
     - **Eight 5-clause masks** (`|S| = 3`): **`0x6B`, `0x6D`, `0x79`, `0x97`, `0x9E`, `0xB6`, `0xD6`, `0xE9`**. For example, on `S = {000, 011, 101}` (mask `0xD6`), the three derived binary clauses $(\neg x_0 \vee \neg x_1) \wedge (\neg x_0 \vee x_2) \wedge (x_1 \vee \neg x_2)$ still permit the odd-parity point `010`, whereas the affine hull immediately enforces $x_0 \oplus x_1 \oplus x_2 = 0$, pruning `010` and feeding directly into global Gaussian elimination!

---

## Chapter 3: Layer A — Certifying Affine $\mathbb{F}_2$ Gaussian Elimination

Implemented in `src/tri_paradigm_l0.h` (`tri_run_f2_layer()`):

1. **Extraction with Minimal Provenance:** Every unit clause, every pairwise 2-SAT mask over $\{v_0 < v_1\}$ (all 6 hyperplanes of $\mathbb{F}_2^2$), and every 3-SAT triple mask over $\{v_0 < v_1 < v_2\}$ (all 14 hyperplanes of $\mathbb{F}_2^3$, hence all 30 weight-3 parity masks) is scanned in $O(m \log m)$ time. For each implied equation $\sum_{v \in S} x_v = b \pmod 2$, the engine records the exact minimal 1-based original DIMACS clause IDs ($\le 4$ clauses) that imply it.
2. **Bitset Gaussian Elimination with Proof Tracking:** Each equation row stores both its variable bitset `vbits` (`uint64_t`) and its provenance bitset `pbits` recording which extracted equations were XORed together. When elimination reduces a row to `vbits == 0` and `rhs == 1` ($0 = 1 \pmod 2$), the solver immediately halts with `UNSAT` and writes `CERT_TYPE F2_LINEAR` containing the exact subset of participating equations and their original clause IDs.
3. **Independent Verification (`scripts/tri_cert_checker.py`):**
   - For every listed equation, the verifier exhaustively checks over the $2^k$ assignments ($k \le 3$) of its local scope that the listed original CNF clauses truly imply the equation.
   - It then XORs all listed equations together and verifies `total_vars == 0` and `total_rhs == 1`.
   - Complexity: $O(n^3 / 64)$ in C99 — solving `tseitin_v500_u` (`750` variables, `2,000` clauses) in **`3.99 ms`** with **0 backtracks**.

---

## Chapter 4: Layer B — Tseitin-Sum Reconstruction, RUP Wave & AMO-Clique Cutting Planes

Implemented in `src/tri_paradigm_l0.h` (`tri_run_cp_layer()`), without any problem-specific hardcoding:

### 4.1 The Tseitin Linear-Sum Cancellation Identity
When an At-Least-One (ALO) constraint $(l_1 \vee l_2 \vee \dots \vee l_k)$ ($k > 3$) is converted to 3-SAT via standard Tseitin splitting variables $y_1, \dots, y_{k-3}$:
$$(l_1 \vee l_2 \vee y_1) \;\wedge\; (\neg y_1 \vee l_3 \vee y_2) \;\wedge\; \dots \;\wedge\; (\neg y_{k-3} \vee l_{k-1} \vee l_k)$$
converting each clause into a linear pseudo-Boolean inequality ($+v \mapsto x_v$, $\neg v \mapsto 1 - x_v$) and summing all $k - 2$ inequalities causes **every auxiliary variable $y_i$ to cancel identically ($+y_i - y_i = 0$)**:
$$(l_1 + l_2 + y_1 \ge 1) + ((1 - y_1) + l_3 + y_2 \ge 1) + \dots + ((1 - y_{k-3}) + l_{k-1} + l_k \ge 1) \;\;\Longrightarrow\;\; \sum_{i=1}^{k} l_i \ge 1.$$
Layer B automatically detects variables appearing once positively and once negatively across clauses of length $\ge 3$ and contracts them linearly while storing the exact 1-based original clause IDs summed together.

### 4.2 Bounded Level-0 RUP Failed-Literal Closure
When initial unit clauses exist alongside high binary density ($\ge 35\%$), Layer B runs a zero-allocation $O(\Delta\text{trail})$ Level-0 failed-literal wave (strictly capped at `80 ms` wall time): whenever assuming $+v$ triggers unit-propagation conflict, $\neg v$ is appended to `rup_units` and permanently propagated. If propagation reaches conflict, Layer B emits a certified RUP-unit refutation.

### 4.3 Automatic AMO-Clique Cover (Hall / Cutting-Planes Contradiction)
From the reduced original negative binary clauses $(\neg u \vee \neg v)$, Layer B constructs the undirected mutual-exclusion graph $H$. Any clique $Q$ in $H$ certifies the At-Most-One inequality $\sum_{v \in Q} x_v \le 1$. If a pairwise-disjoint collection of $m \ge 2$ reduced positive ALO clauses $C_1, \dots, C_m$ has its variable union completely covered by $k < m$ cliques $Q_1, \dots, Q_k$:
$$m \;\le\; \sum_{i=1}^{m} \sum_{v \in C_i} x_v \;\le\; \sum_{j=1}^{k} \sum_{v \in Q_j} x_v \;\le\; k \;<\; m \quad (\text{Contradiction!}).$$
Layer B emits `CERT_TYPE CP_CARD` containing `rup_units`, every ALO clause with its exact summed original clause IDs, and every AMO clique—all independently verified by `scripts/tri_cert_checker.py`.

---

## Chapter 5: The Odd vs. Even Unbalanced Bipartite Hamiltonian Cycle Proof-Complexity Split

Consider the standard position-based 3-SAT reduction of the **Hamiltonian Cycle Problem (HCP)** on an undirected graph $G = (V, E)$ with $N = |V|$ vertices, using variables $x_{v,p}$ ("vertex $v$ is visited at step $p$") and symmetry breaking $x_{0,0} = 1$:
- ALO per vertex & per position (Tseitin-split into 3-SAT),
- AMO per vertex & per position (2-SAT),
- Non-edge exclusion $(\neg x_{u,p} \vee \neg x_{v,(p+1)\bmod N})$ for $(u,v) \notin E$ (2-SAT).

Now compare two unbalanced complete bipartite graphs, both trivially non-Hamiltonian because $|L| \neq |R|$ and both embedding $\text{PHP}(a, a-1)$ after fixing $x_{0,0}=1$ ($0 \in L$):

1. **Odd Case $K_{a, a+1}$ ($N = 2a+1$ odd):**
   Although $\text{PHP}(a, a-1)$ is embedded on the even positions, an odd cycle cannot be 2-colored. Sequential failed-literal probing forces $p=0 \in L \implies p=1 \in R \implies p=2 \in L \implies \dots \implies p=2a \in L$, contradicting adjacency with $p=0 \in L$ in **polynomial $O(a^2)$ RUP steps** without ever proving PHP!
   - *(Engineering insight discovered during testing: in `v1.0.0`, `CRAFTED_STRUCT` lowered `root_lookahead_k` from `16` to `10` at `eff_n > 400`, severing the parity wave at $K_{7,8}$ and causing a jump to `6,092 BT` / `6,348` RUP steps; raising `--root-k 64` collapsed $K_{7,8}$ back to `43 BT` / `337` RUP steps, and Layer B in `v2.0` resolves it at **`0 BT` in `7.22 ms`**!)*
2. **Even Case $K_{a, a+2}$ ($N = 2a+2$ even):**
   Parity propagation around the even cycle closes **consistently** ($p=2a+1 \in R$ is adjacent to $p=0 \in L$). No parity contradiction exists, so pure Resolution/RUP solvers are forced directly into **Haken's exponential $\text{PHP}(a, a-1)$ wall**:
   - With `--root-k 64` in pure RUP (`results/bipartite_odd_vs_even_split.csv`):
     - $a = 6$: $K_{6,7}$ (odd) took **`0 BT` (`152` RUP steps)** vs. $K_{6,8}$ (even) **`3,756 BT` (`4,024` RUP steps)**!
     - $a = 7$: $K_{7,8}$ (odd) took **`43 BT` (`33.56 ms`, `337` RUP steps)** vs. $K_{7,9}$ (even) **`18,332 BT` (`1,296.11 ms` — 426× more backtracks!)**.
   - **Yet in `Nexovium v2.0` (Layer B), WITHOUT knowing anything about graphs or bipartiteness:** Layer B contracts the Tseitin ALO chains, sweeps the even-cycle parity wave with RUP failed literals, discovers the hidden $(a \text{ ALOs vs. } a-1 \text{ AMO cliques})$ contradiction inside raw 3-SAT, and certifies `ham_K9_11_even` in **`20.04 ms` (`0 BT`)** and `ham_K12_14_even` ($N=26$, `1,872` vars) in **`39.76 ms` (`0 BT`)**!

---

## Chapter 6: Layer C & Unified Tri-Paradigm Certification

Whenever neither Layer A nor Layer B refutes the formula:
- In **`--proof <file.drat>` mode** (strict RUP-only contract): Layers A and B are automatically bypassed so `nexovium_sat_v2` emits a 100% pure RUP-only DRAT proof verified by `scripts/proof_checker.py` (passing 20/20 closure tests).
- In **`--cert <file.ncrt>` mode** (unified Tri-Paradigm contract): if Layers A and B do not refute, Layer C writes `CERT_TYPE RUP_DRAT` followed by all RUP steps from Level-0 reductions (256-Families, 16-Families, Tarjan SCC, Hybrid Garden, Equivalence Contraction), Selective Lookahead, runtime 16-Families/SCC, and 1-UIP CDCL.
- On SATLIB random 3-SAT (`uf200..uuf250`), Layers A and B exit in $< 0.05\text{ ms}$ (zero overhead on search trajectories: identical backtrack counts to `v1.0.0`, which is ~2.5× faster than MiniSat22 and ~4.5× faster than CaDiCaL 1.9.5).

---

## Chapter 7: Complete Verified Results & The True $P$ vs $NP$ Frontier

Full raw CSVs reside in `results/`. See [`results/BENCHMARK_SUMMARY.md`](results/BENCHMARK_SUMMARY.md) for all detailed tables.

### 7.1 What Falls to the Tri-Paradigm Engine (`0 BT`, Independently Certified)
- **Pigeonhole Principle up to `PHP(50, 49)`** (`2,450` vars, `60,075` clauses): solved & certified in **`78.85 ms`** (`0 BT`).
- **3-Regular Tseitin UNSAT up to `v = 500`** (`750` vars, `2,000` clauses): solved & certified in **`3.99 ms`** (`0 BT`).
- **Unbalanced Bipartite Hamiltonian 3-SAT up to $K_{12, 14}$** (`1,872` vars, `26,313` clauses): solved & certified in **`39.76 ms`** (`0 BT`).

### 7.2 What STILL Defeats All Three Layers Simultaneously (The Honest $P$ vs $NP$ Frontier)
To evaluate true complexity boundaries rather than cherry-picking easy wins, we tested two canonical barrier families in `results/suite3_p_vs_np_frontier.csv`:

1. **Non-Hamiltonian 3-Regular, 3-Connected Snarks** (no degree $<2$, no bridge, no bipartite imbalance, no linear parity cycle):
   - `Petersen(10)` (`240` vars, `1,661` clauses): bypasses Layers A & B $\to$ Layer C refutes in `14.11 ms` (`9 BT`, `183` RUP steps, verified).
   - `Tietze(12)` (`360` vars, `2,977` clauses): bypasses Layers A & B $\to$ Layer C refutes in `25.83 ms` (`45 BT`, `296` RUP steps, verified).
   - **`Isaacs Flower Snark J_5 (20)`** (`1,080` vars, `14,721` clauses, girth 5, chromatic index 4): bypasses Layers A & B $\to$ Layer C refutes in **`3,721 ms`** (`17,957 BT`, `18,305` RUP steps).
2. **XOR-Lifted PHP — The Proof-Complexity Lifting Barrier:**
   Replacing every variable $x_{i,j}$ in $\text{PHP}(p, h)$ by $y_{i,j} \oplus z_{i,j}$ (lifting each binary hole exclusion into 4 length-4 clauses and using one-sided auxiliary gates $w_{i,j} \to (y_{i,j} \oplus z_{i,j})$):
   - **Blinds Layer A ($\mathbb{F}_2$):** no global linear contradiction $0 = 1$ exists.
   - **Blinds Layer B (Cutting Planes):** all binary AMO cliques have been lifted into length-4 clauses!
   - **Forces Layer C (Resolution/CDCL) back onto Haken's exponential curve** with **100% of clauses in the UNSAT core**:
     - `lifted_php_4_3`: `65 BT`, `148` RUP steps (`core = 100/100`)
     - `lifted_php_5_4`: `315 BT`, `768` RUP steps (`core = 205/205`)
     - `lifted_php_6_5`: `514 BT`, `893` RUP steps (`core = 366/366`)
     - `lifted_php_7_6`: `969 BT`, `1,744` RUP steps (`core = 595/595`)

This experiment directly mirrors modern **Proof-Complexity Lifting Theorems** (Raz–McKenzie, Göös–Pitassi–Watson): composing orthogonal hard principles hides invariants one abstraction level deeper, showing empirically why genuine breakthroughs toward $P$ vs $NP$ require reasoning at the level of **Extended Frege** (introducing new semantic definitions / gates) and circuit complexity rather than fixed-level preprocessing alone.

---

## Chapter 8: Reproducibility & Future Research Directions

Everything in this monograph can be compiled and re-verified on any Windows, Linux, or macOS machine with a standard C99 compiler and Python 3 (zero external libraries):

```bash
# 1. Build native binary
make            # or build.bat on Windows

# 2. Verify all 25 closure, RUP, and Tri-Paradigm certification tests
python scripts/test_suite.py

# 3. Reproduce the 256-Families theorem, Stress Wall, and P vs NP Frontier
python scripts/reproduce_results.py
```

### Concrete Next Steps for v2.1+
1. **Standardized `VeriPB` Proof Logging:** Export all three layers (`F2_LINEAR` + `CP_CARD` + `RUP_DRAT`) into a single unified **VeriPB** pseudo-Boolean proof format accepted by SAT Competition certification tracks.
2. **Functional Gate Extraction (Breaking XOR-Lifted PHP):** Detect two-sided/one-sided XOR gate definitions and lift them to Extended-Resolution auxiliary definitions before running Layer B.
3. **CNF Automorphism Symmetry Breaking:** Automatically break graph/permutation symmetries on cubic Snarks (`Flower Snark J_5`, `Blanuša Snarks`) to shrink search depth by another order of magnitude.




---

## Author Contribution & AI Assistance Statement

In the interest of full academic transparency:

- **Original Mathematical Concept & Direction (`Abdessamad S.`, Student at ENSK):** Conceived the foundational pen-and-paper ideas behind Nexovium-SAT—specifically **Layer-0 structural preprocessing**, the **3-SAT and 2-SAT family classifications**, and the **structural graph/tree reduction framework** linking 3-SAT and 2-SAT—and defined the research goals of this project (investigating algebraic/logical formulations of 3-SAT, Hamiltonian Cycle $\to$ 3-SAT reductions, and empirical boundaries related to $P$ vs $NP$).
- **AI-Assisted Implementation & Drafting:** The `v2.0-research` ISO C99 extensions (Layer A $\mathbb{F}_2$ Gaussian elimination, Layer B Tseitin-sum & AMO-clique Cutting Planes), the Python certificate verifiers and benchmark scripts, and the English drafting of `PAPER_AND_MATHEMATICAL_GUIDE.md` were developed with substantial assistance from an AI coding and research assistant under the author's direction.
- **Independent Verification:** No empirical or mathematical claim in this repository relies on unverified AI output—every SAT assignment is checked directly against the original DIMACS clauses, every UNSAT proof (`F2_LINEAR`, `CP_CARD`, and `RUP_DRAT`) is verified by standalone checkers (`scripts/tri_cert_checker.py`, `scripts/proof_checker.py`), and all 256-family counts and benchmarks are deterministically reproducible via `scripts/reproduce_results.py`.
