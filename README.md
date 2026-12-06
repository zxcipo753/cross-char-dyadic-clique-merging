# Cross-Characteristic Dyadic Clique Merging: Subexponential Bounds for Composite-Modulus Matching-Vector Families and Restricted Set Systems

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

Version 1.1.0, December 7, 2026. [Zenodo DOI 10.5281/zenodo.24890635](https://doi.org/10.5281/zenodo.24890635) · [Paper (PDF)](manuscript/cross-char-dyadic-clique-merging.pdf) · [LaTeX source](manuscript/cross-char-dyadic-clique-merging.tex)

## Results

How large can an unrestricted matching-vector family be modulo six? If an off-diagonal inner product is divisible by three, it must be odd. The paper uses this observation to represent the family by two matrices over different fields. Their diagonal entries are nonzero and their off-diagonal supports are disjoint.

- The rank $h$ of the first matrix bounds the additive energies of the rows of the second. When the second field $D$ is finite, write $A=(\operatorname{rank}_D Z)\log_2|D|$ and $L=\log_2(h+1)$. For $K$ labels, $(\log_2 K)^2\le 9\max\{A,L\}L$.
- For unrestricted families modulo six in dimension $d$, $(\log_2 K)^2\le 18(d+1)\log_2(d+1)$. For modulus $2p^e$ with $p$ an odd prime, the estimate is uniform in $s=p^e-1$. For $d\ge1$ it gives $\log_2 K=O(\sqrt{ds\log_2(2+d/s)}+s\log_2(2+d/s))$, hence $\log_2 K=o(d)$ whenever $p^e=o(d)$.
- For distinct primes $p,q$ and $e\ge1$, prescribe a residue $r_j\bmod p^e$ in each column. On this residue class the off-diagonal entries must equal $a_i c_j\bmod q$, where $a_i\ne0\bmod q$. Each diagonal entry must equal $r_i\bmod p^e$ and differ from $a_i c_i\bmod q$. This includes the canonical matching-vector application for products of two distinct primes.
- The paper also gives bounds for restricted intersections of pairs of set families and for the factorization rank of co-diagonal matrices. It determines the exact rank of the residue-zero indicator on the Boolean cube and gives explicit obstructions to extending the terminal argument.

## Proofs and companion files

The paper gives the double-factorial moment estimate, the constants 9 and 18, the uniform prime-power bound and the endpoint-factor extension. The archived [Lean sources](lean/) cover the directed merge, the ordered energy comparison, several rank factorizations, and the earlier rounded logarithmic bounds with constants 10 and 20. The verification section identifies the relevant declarations and explains which finite counts come from the accompanying computations.

- [Verification scripts](checks/) and [archived results](results/)
- [Modulo-six companion](companion-mod6/), including the twenty-label example

## License

The manuscript is licensed under CC BY 4.0. The formalization and verification code are licensed under the MIT License. [License terms](LICENSE)
