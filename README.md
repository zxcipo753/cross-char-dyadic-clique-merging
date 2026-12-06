# Cross-Characteristic Dyadic Clique Merging: Subexponential Bounds for Composite-Modulus Matching-Vector Families and Restricted Set Systems

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID: [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu (ORCID: [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669))

## Overview

This repository accompanies the preprint *Cross-Characteristic Dyadic Clique Merging: Subexponential Bounds for Composite-Modulus Matching-Vector Families and Restricted Set Systems* (`manuscript/cross-char-dyadic-clique-merging.pdf`).

Using tensor-amplified fibre rank-support and interleaved ordered dyadic clique merging across two fields—with no Polynomial Freiman--Ruzsa (PFR) extraction—we prove:

1. **Ordered Two-Field Energy Collapse, Sumset Growth, and Size Bound (Theorem 1.1):** For arbitrary fields $F, D$ and disjoint off-diagonal support matrices $U \in F^{I \times I}$ and $Z \in D^{I \times I}$ with nonzero diagonals, $K^{t-k} E_k(Z) \le (\operatorname{rank}_F U)^{\binom{2t}{2}} E_t(\delta)$ ($t = 2^{\lceil\log_2 k\rceil}$, exact at flag rank $1$), $E_k(Z) \le (\operatorname{rank}_F U)^{\binom{2t}{2}} t^{2t} K^k$, $K^k \le |S_k(w)| \cdot \Lambda_{\mathrm{sharp}}(\operatorname{rank}_F U, n)$, and (for finite $D$)
   $$(\lfloor \log_2 K \rfloor)^2 \le 10 \max\!\bigl(\lceil \log_2(|D|^{\operatorname{rank}_D Z}) \rceil,\, \operatorname{bits}(\operatorname{rank}_F U)\bigr)\,\operatorname{bits}(\operatorname{rank}_F U).$$
2. **Unrestricted Modulo-$2p^e$, Asymmetric/Twisted Modulo-$p^e q$, and CRT-Cross Families (Theorem 1.2):** For every odd prime power $p^e$, every unrestricted modulo-$2p^e$ matching-vector family in $(\mathbb{Z}/2p^e\mathbb{Z})^d$ satisfies $\log_2 K = O(\sqrt{(p^e - 1)\, d \log(2 + d)} + (p^e - 1)\log(2 + d))$ (with $\log_2 K = o(d/\log d)$ even for growing primes $p \asymp d^{1-\varepsilon}$), and explicit unrestricted modulo-$6$ bound $(\lfloor\log_2 K\rfloor)^2 \le 20(d+1)\operatorname{bits}(d+1)$. The same scale extends to modulo-$p^e q$ families with at most one residue modulo $q$ per column on the $p^e$-fibre (covering all canonical modulo-$pq$ families), to endpoint-factorized residues $a_i c_j \in \mathbb{F}_q^\times$ when $e = 1$, and (with no polynomial-degree lift) to two-field affine hyperplane covers and CRT crosses.
3. **Modulo-$2p^e$ Restricted Set-Intersection Families and Exact Boolean-Cube Rank (Theorem 1.3 & Proposition 1.4):** For arbitrary (non-uniform, asymmetric) subset families $(A_i, B_i)$ in $2^{[n]}$ with $|A_i \cap B_i| \equiv r_i \pmod{2p^e}$ and $|A_i \cap B_j| \not\equiv r_j \pmod{2p^e}$ ($i \ne j$),
   $$(\lfloor \log_2 K \rfloor)^2 \le 10\,(n+1)\bigl((p^e - 1)\operatorname{bits}(n+1) + 1\bigr),$$
   and the Vandermonde feature bound $W(n, p^e - 1) = \sum_{s=0}^{p^e-1} \binom{n}{s}$ is exact on the complete Boolean cube $2^{[n]}$ at residue $0$.
4. **Co-Diagonal Matrix Rank (Corollary 1.5) and Obstructions (Proposition 1.6):** Every $N \times N$ co-diagonal matrix over $\mathbb{Z}/2p^e\mathbb{Z}$ has factorization rank $\Omega_{p^e}((\log N)^2/\log\log N)$, quadratically improving Grolmusz's $\Omega(\log N)$ Ramsey lower bound and sharpening the $\Omega(\log N \cdot \log\log N)$ bound from BDL and bounded-torsion PFR. We also certify four-label terminal-lemma obstructions for unrestricted moduli $12, 15, 30$ and a $20$-label canonical modulo-$6$ order-five single-pivot obstruction ($Q_5 = 4{,}068{,}090$).

## Repository Layout

- `manuscript/cross-char-dyadic-clique-merging.tex` and `.pdf` -- Preprint source and compiled PDF (zero Tectonic warnings).
- `lean/` -- 26 Lean 4.35.0 modules (77 audited theorem declarations, standard kernel axioms only, `leanchecker` replayed).
- `checks/` and `results/` -- Dual Python and C++20 verification scripts and receipts (`lean-axioms.txt`, `lean-replay.txt`, `python.txt`, `cpp.txt`).
- `companion-mod6/` -- Companion canonical modulo-$6$ Lean modules (including the $20$-label order-five obstruction certificate `SixthWitness.lean`) and dual Python/C++20 benchmark checks.

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the cross-characteristic matching-vector and restricted intersection problem, directed the proof strategy, and take full responsibility for the mathematical content of the paper. AI assistants (Codex and Antigravity) contributed substantially to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

- Manuscript (`manuscript/`): CC BY 4.0.
- Lean 4 proofs and verification scripts (`lean/`, `checks/`, `companion-mod6/`): MIT License.
