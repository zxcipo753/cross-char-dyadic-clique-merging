# Cross-Characteristic Dyadic Clique Merging

*Subexponential Bounds for Composite-Modulus Matching-Vector Families and Restricted Set Systems*

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. Version 1.4.0, 7 December 2026. [Peng ORCID](https://orcid.org/0009-0009-2486-2485) · [Wu ORCID](https://orcid.org/0009-0008-3096-1669) · [Manuscript PDF](manuscript/cross-char-dyadic-clique-merging.pdf) · [TeX source](manuscript/cross-char-dyadic-clique-merging.tex).

The [concept DOI](https://doi.org/10.5281/zenodo.24890634) identifies the version series. The [v1.2.0 deposit](https://doi.org/10.5281/zenodo.24895373) contains the earlier modulo-six coefficient of nine.

## Results

Theorem 1.1 bounds all labelled additive collisions of the test rows by the corresponding energy of the coordinate vectors. For dyadic $t\ge k\ge1$ and marking rank $h$, it gives $K^{t-k}E_k(z)\le h^{\binom{2t}{2}}E_t(\delta)$. Equality occurs for the all-ones marking matrix and the coordinate rows at $k=t$.

Theorem 1.2 counts distinct-label ordered cliques in one sum fibre. For arbitrary abelian-group test rows satisfying the directed support condition and $z_i=c-\phi(w_i)$, it gives $K^k\le |S_k(w)|(h+1)^{k^2}$ for every positive integer $k$. With $A=\log_2|H|$ and $L=\log_2(h+1)$, the resulting finite-group bound is $(\log_2K)^2\le(9/2)\max(A,L)L$. The same minimization gives the additive bound $(\log_2 K)^2\le4AL+L^2$, including $A=0$. Its integer-order coefficient tends to $4$ as $A/L$ grows. The rank is that of the original directed matrix.

For unrestricted matching-vector families modulo six, Theorem 3.7 gives $(\log_2 K)^2\le(4+o(1))d\log_2 d$. Corollary 3.8 gives $(\log_2 K)^2\le(723/100)d\log_2(d+1)$ for every $d\ge1$. At each position in an interleaving of two forward cliques, the incoming tests share one column vector and the outgoing tests share one row vector. The product of their two function-space dimensions controls the merge. For each fixed odd prime power $P$, the upper bound has coefficient $2(P-1)$ modulo $2P$ and for the corresponding restricted set pairs. For endpoint-factorized residues with cyclic test group of order $Q$ coprime to $P$, it is $2(P-1)\log_2 Q$, including composite $Q$. In the modulo-six matching-vector code with $N=6^d$ and $X=\log_2 K\to\infty$, this yields $\log_2 N\ge(\log_2(6)/8-o(1))X^2/\log_2 X$.

Theorems 3.3 and 3.4 give bounds for growing prime powers and restricted intersections. Proposition 3.5 determines the fixed-residue rank on the Boolean cube. Section 4 gives collisions that change under endpoint normalization.

## Reproducing the mathematics and tables

- The [main Lean project](lean/) uses Lean 4.35.0 and the Mathlib revision in its manifest. The [original records](results/) cover 26 modules and the axiom closures of 77 declarations. They include the exact energy comparison, the prime-power and Boolean factorizations, affine covers and the four-label witnesses for 12, 15 and 30. The rounded logarithm results in this project are `capLog10` and `sixExplicit`.
- The [modulo-six companion](companion-mod6/) contains all project-specific Lean imports, raw table generators, the [four labelled Table 1 matrices](companion-mod6/data/table1.txt), and Python and C++ counters. Each input line contains the fixture name, number of active labels, total width and the square residue matrix in row order. Only the first active labels index the mark. All columns enter the test-row differences.
- The proofs of the direct bound with coefficient $9/2$, its modulo-six consequence, the basis moment and the shifted scalar inequality are in the manuscript. The growing-prime-power estimate, the general endpoint theorem, and the bidirectional interleaving bound of Theorem 3.7 are analytic. Corollary 3.8 combines a finite integer certificate with an analytic bound for $d\ge2^{18}$. An [independent arithmetic check](companion-mod6/src/check_examples.py) also evaluates the five-label and group examples and all four table rows.

From the repository root, run the two counters on all ten structured tables and all 729 labelled three-point tables with Python 3.10 or later and a C++20 compiler.

```sh
sh companion-mod6/replay.sh
```

To check only the examples, integer-order estimates, and Table 1, run `python3 -B companion-mod6/src/check_examples.py`. The product-rank, cyclic-test and finite-constant checks are in [check_products.py](companion-mod6/src/check_products.py). Run them with `python3 -B companion-mod6/src/check_products.py`.

The [interleaving check](companion-mod6/src/check_interleaving.py) enumerates all 64 three-label reflexive digraphs at lengths 1, 2 and 3 in characteristics two and three, checks equality partitions through length six, and reproduces the 604 intervals in Corollary 3.8. Run `python3 -B companion-mod6/src/check_interleaving.py`. At dimensions $2^{16},2^{20},2^{24}$ the finite inequality gives the respective integer upper bounds $2535,11029,47269$ on $\log_2 K$.

To verify the source fingerprints, run the following commands from the repository root.

```sh
(cd lean && shasum -a 256 -c ../results/source-sha256.txt)
(cd companion-mod6 && shasum -a 256 -c results/source-sha256.txt)
```

The companion uses the same pinned Mathlib revision as the main project. With a built Mathlib checkout at `$CROSS_MATHLIB` and Lean 4.35.0 on the path, run the following from the repository root. The first command checks the complete companion import graph. The second elaborates the four witness modules in a fresh directory and verifies the seven reported axiom closures. The inverse certificate XORs the selected binary rows and proves that each product row is the appropriate coordinate vector. Lake users can also build the companion project from `companion-mod6/lean/` using its toolchain and lockfile.

```sh
python3 companion-mod6/lean/check.py --mathlib "$CROSS_MATHLIB" --imports-only
python3 companion-mod6/lean/check.py --mathlib "$CROSS_MATHLIB" --memory 1070
```

To reproduce the manuscript PDF with Tectonic 0.17.0 and its cached bundle, run this command from the repository root.

```sh
SOURCE_DATE_EPOCH=1796601600 tectonic -X compile --only-cached manuscript/cross-char-dyadic-clique-merging.tex
```

The [witness check](companion-mod6/results/witness-check.txt) and [counter replay](companion-mod6/results/table-replay.txt) record these computations. The earlier standalone kernel replays are preserved in the main and companion results directories.

## Author contributions and use of AI

Qian Peng and Peiwei Wu posed the problem, directed the proof strategy, and take responsibility for the paper. Codex and Antigravity assisted with proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

The manuscript is licensed under CC BY 4.0. The Lean proofs, scripts and companion code are licensed under the MIT License. See [LICENSE](LICENSE).
