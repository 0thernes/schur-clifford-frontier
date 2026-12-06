# System & Proof Architecture (`docs/architecture.md`)

`schur-clifford-frontier` combines a **zero-Mathlib Lean 4.35.0 formal proof library** with a **six-language exact verification harness**, **bounded/state-machine formal checks**, **quarantined numerical companions**, and an **AMS-LaTeX manuscript + interactive Lean Blueprint site**.

## 1. Layered Verification Architecture

```
+-------------------------------------------------------------------------+
| Tier 1: Machine-Checked Proofs (Zero-Mathlib Lean 4.35.0, module mode)  |
|  Core -> Pillar1HGP, Pillar2Defect, Pillar3PrimePower,                  |
|          Pillar4TwoLocal, Pillar5Galois                                 |
|  NonVacuity (7 witnesses) | AdversarialTests (6 sharpness refutations)  |
|  VerifyAxioms (33 targets) | VerifyAllDecls (717 SchurClifford.* decls) |
|  PalomarChallenge <-> PalomarSolution -> 6-Kernel Comparator (CI)       |
+-------------------------------------------------------------------------+
                                   |
                                   v
+-------------------------------------------------------------------------+
| Tier 2: Six Independent Exact Zero-Float Implementations                |
|  1. Python (src/schur_clifford/engine.py)                               |
|  2. Brute-Force Naive Oracle (reference/oracle.py)                      |
|  3. ISO C11 + Dual-ABI x86-64 NASM (native/c/, native/asm/)             |
|  4. ISO C++20 (native/cpp/schur_tensor_cpp20.cpp)                       |
|  5. Safe Rust #![forbid(unsafe_code)] (native/rust/src/main.rs)         |
|  6. Zig 0.17.0 (native/zig/schur_verifier.zig)                          |
|  ==> Identical Canonical JSON SHA-256: ba16da522768c0c2...acb6c8439     |
+-------------------------------------------------------------------------+
                                   |
                                   v
+-------------------------------------------------------------------------+
| Tier 3: Auxiliary Numerical Companions (numerical_approximation ONLY)   |
|  - QGTL (vendored commit 770994aa) + QRNG (10,000 deterministic trials) |
|  - Moonlab 1.2.1 WASM 3-qubit E6 Clifford state-vector simulator        |
|  - Eshkol / R7RS Scheme forward-mode dual-number AD                     |
|  Strictly quarantined: zero inputs to Lean proofs or exact digests.     |
+-------------------------------------------------------------------------+
                                   |
                                   v
+-------------------------------------------------------------------------+
| Tier 4: Publication, Blueprint & Provenance                             |
|  - AMS-LaTeX manuscript (paper/main.tex -> dist/*.pdf & arxiv tarball)  |
|  - Static WCAG 2.2 AA Observatory + SVG Lean Blueprint (site/)          |
|  - LF-normalized SHA-256 manifests + RFC 3161 (.tsr) + Bitcoin (.ots)   |
+-------------------------------------------------------------------------+
```

## 2. Module Dependency Graph (`lean/SchurClifford/`)

- `Core.lean`: Zero-Mathlib commutative ring (`CRing`), field (`CField`), Schur product, strict CSS preservation (`StrictCSSPreserving`), discrete 3rd finite difference (`diff3`), `IsDegLe2` obstruction theorem (`not_degLe2_of_diff3_ne_zero`), and binary-tree / divide-and-conquer `checkPow2` / `countPow2` soundness lemmas.
- `Pillar1HGP.lean`: Conditional HGP Schur saturation (`t1a` first-block under $H_1$ no-zero-column + $\ker H_2$ full support; `t1b` both-block adding $H_2$ full row rank), concrete $\mathrm{HGP}[[13,1,3]]_5$ (`t1c`), and 3 sharp hypothesis-drop counterexamples including duplicate rows (`t1d`).
- `Pillar2Defect.lean`: Universal Schur-defect auto-CSS (`t2a`), cubic additive-degree-$>2$ criterion (`t2b`), and two concrete separation examples $[[4,1,2]]_5$ vs. $\mathrm{RS}[[10,1,3]]_{11}$ (`t2c`).
- `Pillar3PrimePower.lean`: Exact $\mathbb{F}_8$ and $\mathbb{F}_9$ finite fields, universal $\mathbb{F}_8$ Frobenius ceiling requiring full $C_X$ coordinate support (`t3a`), Refutation \#1 $[[12,4,2]]_8$ (`t3b`), reverse $\mathbb{F}_8$ separation (`t3c`), and universal $\mathbb{F}_9$ disjunction ceiling requiring full $C_X$ support with two-way witnesses (`t3d`).
- `Pillar4TwoLocal.lean`: 4th finite difference (`diff4`), `IsDegLe3` & `not_degLe3_of_diff4_ne_zero`, conditional general 2-local cubic (`t4a`) and quartic (`t4b`) CSS preservation and witness-gated additive-degree escape, concrete verified 56/56 linear-factor mode selection on $Q_3^* = [[64,56,2]]_5$ (`t4a-Q3*`), vanishing of weights for coordinatewise trilinear forms vanishing on $C_X \times D \times D$ & $Q_3^*$ weighted-square uniformity no-go (`t4c`), and 29-term dual tensor rigidity certificate on $\mathrm{HGP}[[13,1,3]]_5$ (`t4d`).
- `Pillar5Galois.lean`: Bijective `aglGen` generators on `Fin 16` and direct `AglEquiv` 21-representative reduction of all 32,768 encoded $(p,q)$ pairs (`t5a`), explicit derivative-rank-14 checks on 7 quartic representative inputs (`t5b`), formalized auxiliary arbitrary-$n$ binary linear-algebra hyperplane lemma (`t5c`), and $E_6 \le \mathrm{Sp}(6,\mathbb{F}_2)$ irreducibility via $z^6+z^3+1$ (`t5d`).
- `NonVacuity.lean` (7 witnesses) & `AdversarialTests.lean` (6 sharpness refutations): Explicit witness habitation and hypothesis-drop refutations.
- `VerifyAxioms.lean` (33 targets) & `VerifyAllDecls.lean` (717 `SchurClifford.*` declarations): Complete axiom audits.
- `PalomarChallenge.lean` & `PalomarSolution.lean`: Frozen public interface for six-kernel `lake comparator --config comparator.json --paranoid`.

## 3. Data & Artifact Flow

1. `scripts/generate_data.py` runs the Python engine and naive oracle, writes `data/canonical_certificates.json` and `results/canonical_digest.json`, and checks SHA-256 parity.
2. Each native engine emits the exact same canonical JSON schema; `results/cross_language_verification.json` records all 6 SHA-256 hashes.
3. `scripts/generate_figures.py` renders 4 vector PDF figures (`paper/figures/`) and PNG previews (`docs/media/`) strictly from verified JSON outputs (no hand-typed numbers).
4. `scripts/build_blueprint.py` builds the WCAG 2.2 AA observatory (`site/index.html`) and interactive SVG Lean Blueprint (`site/blueprint/index.html`).
5. `scripts/generate_manifests.py` and `scripts/stamp_timestamps.py` freeze LF-normalized SHA-256 digests and bind DigiCert RFC 3161 (`.tsr`) and 3-calendar Bitcoin OpenTimestamps (`.ots`) proofs.
