# Literature Search Log & Citation Audit (`docs/literature-search-log.md`)

## Search Protocol (Pre-Proof & Pre-Publication)

Before formalizing Pillars I–V, we surveyed the 2026 quantum error-correction and Clifford-hierarchy literature across arXiv (`quant-ph`, `cs.IT`, `math.CO`) and Crossref to verify:
1. Exact open-problem statements and notation in Guzmán-Vega et al. (`arXiv:2611.31953v1`), Wang & Zhang (`arXiv:2610.06402v1`), and de Silva & Lautsch (`arXiv:2609.11903v1`).
2. Whether any prior publication had already proved conditional HGP Schur saturation, the $\mathbb{F}_8$ Refutation \#1 counterexample, 56/56 2-local escape on $Q_3^* = [[64,56,2]]_5$, or the 21-representative $\mathrm{AGL}(4,2)$ reduction of four-qubit Galois cocycles.
3. Exact DOI, author list, title, year, and retraction status for every cited reference in `paper/references.bib`.

## Live Automated Citation Verification (`results/citation_audit.json`)

Executed via `python scripts/check_citations.py`:
- **Total citations in `paper/references.bib`:** `17` (`min_title_jaccard = 0.8333`, threshold `>= 0.70`)
- **Crossref DOI live-verified:** `13 / 13` (HTTP 200, metadata & title-Jaccard $\ge 0.70$ matched, `0` retractions / `0` expressions of concern)
- **arXiv preprints live-verified:** `4 / 4` (`2609.11903`, `2610.06402`, `2611.31953`, `0810.5108` — all live HTTP 200 on `arxiv.org`, title-Jaccard $\ge 0.70$, `0` withdrawn)
- **Fabricated / unverified citations:** `0`

## Key Anchor Works

1. **Guzmán-Vega, Jiménez-Cervantes, Sarmiento-Rosales (2026), `arXiv:2611.31953v1`:** Established the prime-field Schur saturation Clifford ceiling and posed OP1(a), OP1(b), OP2, OP3/4 (Section 6.1). Addressed in Pillars I–IV (partial progress on OP1(a) via conditional HGP saturation plus 3 computed LP/BB instances; algebraic criteria and separations for OP1(b), OP2 over $\mathbb{F}_8, \mathbb{F}_9$, and OP3/4 on $Q_3^* = [[64,56,2]]_5$ vs. $\mathrm{HGP}13$).
2. **Wang & Zhang (2026), `arXiv:2610.06402v1`:** Classified $\mathsf{SC}(n)$, proved $\mathcal{C}_k(n) \subseteq \mathsf{GSC}(n)$ for $k \le 4$ or $n \le 3$, and left Conjecture 2 ($n=4, k \ge 5$) open over 32,768 Galois cocycles. Pillar V certifies a finite 21-representative reduction (`T5a`) and explicit derivative-rank-14 checks on 7 quartic representative inputs (`T5b`), complemented by full $\mathrm{AGL}(4,2)$ BFS orbit verification in six exact engines; Conjecture 2 itself remains open.
3. **de Silva & Lautsch (2026), `arXiv:2609.11903v1`:** Disproved the 19-year-old $\mathsf{GSC}$ conjecture in $\mathcal{C}_5(5) \setminus \mathsf{GSC}(5)$ via an irreducible $E_6$ symplectic pair in $\mathrm{Sp}(6,\mathbb{F}_2)$. Independently certified in Lean 4 (`t5d_e6_sp6_f2_irreducibility`) and cross-checked in Moonlab WASM.
4. **Foundational Foundations (1996–2024):** Calderbank–Shor (1996), Steane (1996), Gottesman–Chuang (1999), Zeng–Chen–Chuang (2008), Eastin–Knill (2009), Beigi–Shor (2010), Bravyi–Haah (2012), Campbell–Anwar–Browne (2012), Tillich–Zémor (2014), Cui–Gottesman–Krishna (2017), Rengaswamy et al. (2020), Panteleev–Kalachev (2022), Bravyi et al. (2024), Provost–Vallee (1980).
