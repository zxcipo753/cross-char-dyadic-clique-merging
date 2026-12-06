# Cross-Characteristic Dyadic Clique Merging

*Subexponential Bounds for Composite-Modulus Matching-Vector Families and Restricted Set Systems*

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. Version 1.3.0, 7 December 2026. [Peng ORCID](https://orcid.org/0009-0009-2486-2485) · [Wu ORCID](https://orcid.org/0009-0008-3096-1669) · [Manuscript PDF](manuscript/cross-char-dyadic-clique-merging.pdf) · [TeX source](manuscript/cross-char-dyadic-clique-merging.tex).

The [concept DOI](https://doi.org/10.5281/zenodo.24890634) identifies the version series. The [v1.2.0 deposit](https://doi.org/10.5281/zenodo.24895373) contains the earlier modulo-six coefficient of nine.

## Results

Theorem 1.1 bounds all labelled additive collisions of the test rows by the corresponding energy of the coordinate vectors. For dyadic $t\ge k\ge1$ and marking rank $h$, it gives $K^{t-k}E_k(z)\le h^{\binom{2t}{2}}E_t(\delta)$. Equality occurs for the all-ones marking matrix and the coordinate rows at $k=t$.

Theorem 1.2 counts distinct-label ordered cliques in one sum fibre. For arbitrary abelian-group test rows satisfying the directed support condition and $z_i=c-\phi(w_i)$, it gives $K^k\le |S_k(w)|(h+1)^{k^2}$ for every positive integer $k$. With $A=\log_2|H|$ and $L=\log_2(h+1)$, the resulting finite-group bound is $(\log_2K)^2\le(9/2)\max(A,L)L$. The same minimization gives the additive bound $(\log_2 K)^2\le4AL+L^2$, including $A=0$. Its integer-order coefficient tends to $4$ as $A/L$ grows. The rank is that of the original directed matrix.

An unrestricted matching-vector family modulo six in dimension $d\ge1$ satisfies $(\log_2 K)^2\le8d\log_2(d+1)$. Theorem 3.3 also treats twice an odd prime power and endpoint-factorized residues. Theorem 3.4 and Proposition 3.5 give restricted-intersection bounds and exact fixed-residue ranks on the Boolean cube. Theorem 3.7 bounds products of marking tests in the original vector coordinates. For each fixed odd prime power $P$, it gives $(\log_2 K)^2\le(3(P-1)+o(1))d\log_2 d$ modulo $2P$, with leading coefficient at most six modulo six. Corollary 3.8 sharpens the all-dimensions modulo-six coefficient to $63/8$. The same asymptotic coefficient as in Theorem 3.7 applies to the set pairs. For endpoint-factorized residues in a cyclic test group of order $Q$ coprime to $P$, the coefficient becomes $3(P-1)\log_2 Q$. This includes composite $Q$. Section 4 explains the distinction between a raw collision and one surviving endpoint normalization.

## Reproducing the mathematics and tables

- The [main Lean project](lean/) uses Lean 4.35.0 and the Mathlib revision in its manifest. The [original records](results/) cover 26 modules and the axiom closures of 77 declarations. They include the exact energy comparison, the prime-power and Boolean factorizations, affine covers and the four-label witnesses for 12, 15 and 30. The rounded logarithm results in this project are `capLog10` and `sixExplicit`.
- The [modulo-six companion](companion-mod6/) contains all project-specific Lean imports, raw table generators, the [four labelled Table 1 matrices](companion-mod6/data/table1.txt), and Python and C++ counters. Each input line contains the fixture name, number of active labels, total width and the square residue matrix in row order. Only the first active labels index the mark. All columns enter the test-row differences.
- The proofs of the direct bound with coefficient $9/2$, its modulo-six consequence, the basis moment and the shifted scalar inequality are in the manuscript. The growing-prime-power estimate and the general endpoint theorem are analytic. An [independent arithmetic check](companion-mod6/src/check_examples.py) also evaluates the five-label and group examples and all four table rows.

From the repository root, run the two counters on all ten structured tables and all 729 labelled three-point tables with Python 3.10 or later and a C++20 compiler.

```sh
sh companion-mod6/replay.sh
```

To check only the examples, integer-order estimates, and Table 1, run `python3 -B companion-mod6/src/check_examples.py`. The product-rank, cyclic-test and finite-constant checks are in [check_products.py](companion-mod6/src/check_products.py). Run them with `python3 -B companion-mod6/src/check_products.py`. To verify the archived source fingerprints, run the following commands from the repository root.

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

Qian Peng and Peiwei Wu conceived the research program, posed the cross-characteristic matching-vector and restricted intersection problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

The manuscript is licensed under CC BY 4.0. The Lean proofs, scripts and companion code are licensed under the MIT License. See [LICENSE](LICENSE).
