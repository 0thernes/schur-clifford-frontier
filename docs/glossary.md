# Glossary (`docs/glossary.md`)

- **$\mathrm{AGL}(4,2)$:** The affine general linear group $\mathrm{GL}(4,\mathbb{F}_2) \ltimes \mathbb{F}_2^4$ of order $20{,}160 \times 16 = 322{,}560$, acting simultaneously on four-qubit Galois cocycle pairs $(p, q \bmod \mathrm{RM}(1,4))$.
- **Clifford Ceiling:** The collapse of all strictly CSS-preserving 1-local diagonal gates to additive polynomial degree $\le 2$ (`IsDegLe2`, Clifford hierarchy level $\le 2$) whenever a prime-field CSS code is Schur-saturated.
- **Clifford Hierarchy ($\mathcal{C}_k(n)$):** Recursive family of $n$-qudit unitaries with $\mathcal{C}_1 = \mathcal{P}_n$ (Pauli group) and $\mathcal{C}_k = \{U : U \mathcal{P}_n U^\dagger \subseteq \mathcal{C}_{k-1}\}$.
- **CSS Code:** Calderbank–Shor–Steane stabilizer code defined by linear subspaces $C_X \subseteq D = C_Z^\perp \subseteq R^n$.
- **Frobenius–Schur Product ($D * D^{(p)}$):** Linear span of coordinatewise products $(u_i v_i^p)_{i=1}^n$ for $u, v \in D$ over $\mathbb{F}_{p^r}$; governs the exact Clifford ceiling over $\mathbb{F}_8$ (`T3a`) and enters the $\mathbb{F}_9$ disjunction ceiling (`T3d`).
- **Generalized Semi-Clifford ($\mathsf{GSC}(n)$):** Gates of the form $C_1 D C_2$ where $C_1, C_2 \in \mathcal{C}_2(n)$ are Clifford and $D$ is diagonal (possibly up to a monomial/Clifford frame); disproved as equal to $\mathcal{C}_k(n)$ at $n=5, k=5$ by de Silva & Lautsch (2026).
- **Hypergraph-Product (HGP) Code:** Quantum LDPC CSS code $\mathrm{HGP}(H_1, H_2)$ of blocklength $N = n_1 n_2 + r_1 r_2$ constructed from two classical parity-check matrices $H_1, H_2$ (Tillich & Zémor 2014).
- **Palomar Comparator:** Lean 4 `module`-isolated verification harness (`lake comparator --config comparator.json --paranoid`) checking `PalomarChallenge.lean` vs. `PalomarSolution.lean` across six independent kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- **Reed–Muller Quotient ($\mathbb{F}_2^{\mathbb{F}_2^4} / \mathrm{RM}(1,4)$):** The 11-dimensional space of 4-variable Boolean functions modulo affine functions (degree $\le 1$), containing $2^{11} = 2{,}048$ elements.
- **Schur (Hadamard) Product ($u * v$):** Coordinatewise product $(u * v)_i = u_i v_i$; a code $D \subseteq F^n$ is *Schur-saturated* if $D * D = F^n$.
- **Schur-Defect Space ($A_d(C_X, D)$):** The annihilator $(C_X * D^{*(d-1)})^\perp$ of dimension $\kappa_d$; every $\alpha \in A_d$ yields a strictly CSS-preserving power phase $F_\alpha^{(d)}(x) = \sum \alpha_i x_i^d$.
- **Strict CSS Preservation (`IsStrictlyCSS`):** Condition $F(r + c) = F(r)$ for all $r \in D$ and $c \in C_X$.
- **Symplectic Group ($\mathrm{Sp}(6, \mathbb{F}_2)$):** Group of $6 \times 6$ binary matrices preserving the standard non-degenerate alternating form $\omega$ on $\mathbb{F}_2^6$ (containing $135$ maximal isotropic Lagrangian subspaces).
