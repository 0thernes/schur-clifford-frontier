# Breaking and Mapping the Clifford Ceiling (`schur-clifford-frontier`)

Zero-Mathlib Lean 4.35.0 formal proofs and six-language exact verification resolving four Clifford-ceiling open problems (`arXiv:2611.31953v1`), reducing all 32,768 four-qubit Galois cocycles (`arXiv:2610.06402v1`) to exactly 21 $\mathrm{AGL}(4,2)$-orbits, and independently certifying $E_6 \le \mathrm{Sp}(6,\mathbb{F}_2)$ irreducibility (`arXiv:2609.11903v1`).

[![Build Standard](https://img.shields.io/badge/Build%20Standard-v1.2.0-0a66c2)](repo.yaml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20zero--Mathlib-4b32c3)](lean/VerifyAxioms.lean)
[![Verification CI](https://img.shields.io/github/actions/workflow/status/0thernes/schur-clifford-frontier/ci.yml?label=6-Kernel%20%26%20Multi-Lang%20CI)](https://github.com/0thernes/schur-clifford-frontier/actions/workflows/ci.yml)
[![Project Status: Active](https://img.shields.io/badge/repostatus-Active-brightgreen.svg)](https://www.repostatus.org/#active)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Paper%20%26%20Docs-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--8168--9648-a6ce39)](https://orcid.org/0009-0006-8168-9648)

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`) · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`
- **Preprint PDF:** [`dist/Donahue_2026_schur_clifford_frontier.pdf`](dist/Donahue_2026_schur_clifford_frontier.pdf) · **Clean-room arXiv tarball:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Interactive Observatory & Lean Blueprint:** <https://0thernes.github.io/schur-clifford-frontier/> (`site/index.html`, `site/blueprint/index.html`)
- **Review Status:** Independent research preprint (not externally peer-reviewed; see [`LIMITATIONS.md`](LIMITATIONS.md), [`CLAIMS.md`](CLAIMS.md), and [`ERRATA.md`](ERRATA.md)).

---

## 5-Second Proof Verification (Verbatim Lean 4.35.0 `#print axioms`)

All **20 headline theorems**, **7 non-vacuity witnesses**, and **6 adversarial sharpness refutations** (33 named targets total, backed by an exhaustive `VerifyAllDecls.lean` metaprogram sweep across all **718** `SchurClifford.*` declarations) compile with `lake build --wfail` in pure zero-Mathlib **Lean 4.35.0** with **zero warnings**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero `Lean.ofReduceBool`**, and **zero custom axioms**, verified in repository CI via `leanchecker --fresh` and `lake comparator --config comparator.json --paranoid` (see [`docs/statement-fidelity.md`](docs/statement-fidelity.md) for exact paper-to-Lean bridges).

The block below is verified byte-for-byte against [`results/lean_axioms.txt`](results/lean_axioms.txt) by `python scripts/check_readme_axioms.py` in CI:

<!-- BEGIN_LEAN_AXIOMS -->
```text
'SchurClifford.Palomar.t1a_hgp_block1_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t1b_hgp_full_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t1c_hgp_rep3_saturated' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t1d_hgp_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t2a_schur_defect_auto_css' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t2b_cubic_defect_nonclifford' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t2c_defect_separation' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t3a_gf8_frobenius_ceiling' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t3b_gf8_refutation1' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t3c_gf8_reverse_sep' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t3d_gf9_disjunction_ceiling' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t4a_universal_2local_escape' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t4b_universal_level4_escape' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t4a_q3_star_56_modes_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t4c_1local_and_3copy_nogo' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t4d_hgp13_rigidity' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t5a_agl42_collapse_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.Palomar.t5b_quartic_full_rank_14' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t5c_rank2_hyperplane' depends on axioms: [propext, Quot.sound]
'SchurClifford.Palomar.t5d_e6_irreducibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchurClifford.NonVacuity.nv_pillar1_hgp_hypotheses_inhabited' depends on axioms: [propext, Quot.sound]
'SchurClifford.NonVacuity.nv_pillar2_defect_hypotheses_inhabited' depends on axioms: [propext, Quot.sound]
'SchurClifford.NonVacuity.nv_pillar3_gf8_hypotheses_inhabited' depends on axioms: [propext, Quot.sound]
'SchurClifford.NonVacuity.nv_pillar3_gf9_hypotheses_inhabited' depends on axioms: [propext, Quot.sound]
'SchurClifford.NonVacuity.nv_pillar4_2local_hypotheses_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SchurClifford.NonVacuity.nv_pillar4_3copy_nogo_hypotheses_inhabited' depends on axioms: [propext, Quot.sound]
'SchurClifford.NonVacuity.nv_pillar5_rank2_hypotheses_inhabited' depends on axioms: [propext]
'SchurClifford.AdversarialTests.adv_hgp_false_variant_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SchurClifford.AdversarialTests.adv_defect_false_variant_refuted' depends on axioms: [propext, Quot.sound]
'SchurClifford.AdversarialTests.adv_gf8_naive_classical_ceiling_refuted' depends on axioms: [propext, Quot.sound]
'SchurClifford.AdversarialTests.adv_q3_1local_addressability_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SchurClifford.AdversarialTests.adv_2local_nonorth_chi_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SchurClifford.AdversarialTests.adv_e6_lagrangian_invariance_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
<!-- END_LEAN_AXIOMS -->

---

## Five Linked Mathematical Pillars

| Pillar | Frontier Target | Key Verified Results | Lean Module |
| --- | --- | --- | --- |
| **I** | OP1(a) qLDPC / HGP Saturation | Universal HGP Schur saturation $D * D = F^{n_1 n_2 + r_1 r_2}$ over **any field $F$** (`T1a`–`T1b`), concrete $\mathrm{HGP}[[13,1,3]]_5$ (`T1c`), 3 sharp hypothesis-drop counterexamples (`T1d`), plus LP/BB saturation (`12/12`, `15/15`, `26/26` verified in the 6 exact engines outside Lean). | `Pillar1HGP.lean` |
| **II** | OP1(b) Schur-Defect Promotion | Universal automatic strict CSS promotion of $A_d(C_X,D)$ over **any commutative ring $R$** (`T2a`), cubic non-Clifford criterion $6 F_\alpha^{(3)}(r) \ne 0$ (`T2b`), and separation between trivial $[[4,1,2]]_5$ ($\kappa_3=2, \dim Q_3=0$) and non-Clifford $\mathrm{RS}[[10,1,3]]_{11}$ ($\kappa_3=4, \dim Q_3=1$) (`T2c`). | `Pillar2Defect.lean` |
| **III** | OP2 Prime-Power Fields ($\mathbb{F}_8, \mathbb{F}_9$) | **Refutation \#1 (`T3b`):** Explicit $[[12,4,2]]_8$ code with classical rank $12$ yet Frobenius rank $11$, admitting strictly CSS-preserving non-Clifford $F(x)=\sum x_i^7$ ($0 / 262{,}144$ CSS violations, $\Delta^3 \ne 0$). Universal $\mathbb{F}_8$ Frobenius ceiling (`T3a`), reverse $\mathbb{F}_8$ separation (`T3c`), and universal $\mathbb{F}_9$ disjunction ceiling with two-way witnesses $(6,5)$ & $(5,8)$ (`T3d`). | `Pillar3PrimePower.lean` |
| **IV** | OP3/4 Two-Local Escape & Addressability | Universal 2-local level-3 ($Q_{\mathrm{unif}}\langle \chi,x\rangle$, `T4a`) and level-4 ($Q_{\mathrm{unif}}^2$, `T4b`) escape; **all 56/56** logical modes individually addressable on $Q_3^* = [[64,56,3]]_5$ (`T4a-Q3*`); universal 3-copy CCZ & 1-local addressability no-go (`T4c`); sharp contrast with complete 2-local cubic rigidity ($\dim Q_3^{(2)}=0$) on $\mathrm{HGP}[[13,1,3]]_5$ (`T4d`). | `Pillar4TwoLocal.lean` |
| **V** | 4-Qubit $\mathsf{GSC}$ & $E_6$ $\mathrm{Sp}(6,\mathbb{F}_2)$ | Exact **21-orbit** $\mathrm{AGL}(4,2)$ collapse of all $32{,}768$ four-qubit Galois cocycles (`T5a`); all 7 quartic orbits ($16{,}384$ cocycles) achieve full derivative rank 14 (`T5b`); universal arbitrary-$n$ rank-2 stabilizer hyperplane (`T5c`); independent $E_6 \le \mathrm{Sp}(6,\mathbb{F}_2)$ irreducibility ($0/135$ Lagrangians via irreducibility of $z^6+z^3+1 \in \mathbb{F}_2[z]$, `T5d`). *Wang–Zhang Conjecture 2 remains open.* | `Pillar5Galois.lean` |

### Visual Overview

![Pillars I and II: Universal HGP Saturation and Schur-Defect Separation](docs/media/fig1_hgp_schur_map.png)
![Pillar III: Prime-Power F8 and F9 Classical vs Frobenius Schur Ranks](docs/media/fig2_f8_f9_separation.png)
![Pillar IV: 56/56 Two-Local Mode Escape on Q3* vs HGP13 Rigidity](docs/media/fig3_2local_escape_addressability.png)
![Pillar V: Exact 21-Orbit AGL(4,2) Cardinality Spectrum](docs/media/fig4_agl42_21orbits.png)

---

## Six-Language Exact Consensus + Quarantined Numerical Companions

All finite invariants across Pillars I–V are computed with **zero floating-point arithmetic** by six independent engines sharing the exact same canonical JSON SHA-256 digest:

```text
ba16da522768c0c25e89c77dd0874a5025d85f8640dcbc7d674d05aacb6c8439
```

| Engine | Implementation | Epistemic Tier | Verification Checks |
| --- | --- | --- | --- |
| **1. Python (Canonical)** | `src/schur_clifford/engine.py` | Exact algebraic | `pytest`, `hypothesis`, 8/8 code mutants (`scripts/mutate.py`), `ruff`, `mypy` |
| **2. Naive Brute-Force Oracle** | `reference/oracle.py` | Exact algebraic | Independent reference implementation (`B12`) |
| **3. ISO C11 + x86-64 NASM** | `native/c/clifford_ceiling_c11.c`, `native/asm/gf8_schur_kernel.asm` | Exact algebraic | `-Wall -Wextra -Werror`, dual Win64/SysV ABI, 100k fuzz + libFuzzer, ASan/UBSan, `cbmc_harness` (`-DCBMC`) |
| **4. ISO C++20** | `native/cpp/schur_tensor_cpp20.cpp` | Exact algebraic | `-std=c++20 -Wall -Wextra -Werror` |
| **5. Safe Rust** | `native/rust/src/main.rs` | Exact algebraic | `#![forbid(unsafe_code)]`, `#![deny(clippy::all)]`, zero crates, `cargo test`, `clippy --all-targets -- -D warnings` |
| **6. Zig 0.17.0** | `native/zig/schur_verifier.zig` | Exact algebraic | `zig test`, `-O ReleaseSafe` |
| **Aux-1: QGTL + QRNG** | `native/c/tsotchke_quantum_bridge.c` (`third_party/qgtl`, `third_party/quantum_rng`) | `numerical_approximation` | Fubini-Study / Berry analytic err `1.11e-16`; 10,000 QRNG trials `0` failures |
| **Aux-2: Moonlab 1.2.1 WASM** | `scripts/run_moonlab_e6.mjs` (`third_party/moonlab/moonlab.wasm`) | `numerical_approximation` | 9-gate & 8-gate 3-qubit $E_6$ circuits; Pauli conjugation err `2.22e-16` |
| **Aux-3: Eshkol / R7RS AD** | `eshkol/clifford_ceiling_ad.esk`, `eshkol/run_eshkol_ad.mjs` | `numerical_approximation` | Native LLVM JIT `eshkol-run v1.3.6-evolve -r` (R7RS fallback); dual-number AD $\partial_\theta g_{11}(1.15)$ err `8.88e-16` |

---

## Quickstart

Clone and verify everything from a clean checkout:

```bash
git clone https://github.com/0thernes/schur-clifford-frontier.git
cd schur-clifford-frontier

# 1. Python environment & full test suite
python -m venv .venv
# Linux/macOS: source .venv/bin/activate
# Windows PowerShell: .\.venv\Scripts\Activate.ps1
pip install -r requirements.lock.txt
pip install --no-deps -e .
pytest -v

# 2. Zero-Mathlib Lean 4.35.0 proofs + 33-target & exhaustive 718-decl axiom audit + fresh leanchecker
cd lean
lake build --wfail
lake build PalomarChallenge
lake env lean VerifyAxioms.lean
lake env lean VerifyAllDecls.lean
lake env leanchecker --fresh PalomarSolution
cd ..
python scripts/check_readme_axioms.py
python scripts/mutate.py
```

## Usage Examples

Run the standalone canonical vs. naive oracle digest verification:

```bash
python examples/quickstart.py
```

Run native exact verifiers and auxiliary numerical companions:

```bash
# ISO C11 + x86-64 NASM kernel, 100k fuzz harness, & CBMC bounded harness
cd native/c && make test && cd ../..

# Safe Rust (#![forbid(unsafe_code)], #![deny(clippy::all)])
cd native/rust && cargo test && cargo clippy --all-targets -- -D warnings && cargo run --release -- --json && cd ../..

# Zig 0.17.0
cd native/zig && zig test schur_verifier.zig && zig run -O ReleaseSafe schur_verifier.zig -- --json && cd ../..

# Auxiliary numerical companions (quarantined numerical_approximation)
node scripts/run_moonlab_e6.mjs
node eshkol/run_eshkol_ad.mjs
```

Or use one-word `just` commands (`just reproduce`, `just test`, `just lint`, `just lean`, `just native`, `just paper`, `just timestamps`). Full step-by-step instructions are in [`REPLICATION.md`](REPLICATION.md).

---

## Epistemic Boundaries & Maintenance Status

- **Status:** Active (`v1.1.0`, archival research release · [Software Heritage Archive](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/0thernes/schur-clifford-frontier), `v1.0.0` snapshot `swh:1:snp:1e58851ad4961ba1ea57bb6a9c0705bfadf12bad`).
- **Open Problems Preserved Honestly:** Wang & Zhang Conjecture 2 ($\mathcal{C}_k(4) \subseteq \mathsf{GSC}(4)$) remains **OPEN**; **`0 / 2,000`** cross-archive Mega-Atlas grand open problems are claimed retired.
- **Full Governance & Audit Trail:** [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`docs/statement-fidelity.md`](docs/statement-fidelity.md) · [`docs/verification.md`](docs/verification.md) · [`docs/threat-model.md`](docs/threat-model.md) · [`docs/reviews/red-team-review.md`](docs/reviews/red-team-review.md) · [`HARDENING_LOG.md`](HARDENING_LOG.md) · [`CITATION.cff`](CITATION.cff).
