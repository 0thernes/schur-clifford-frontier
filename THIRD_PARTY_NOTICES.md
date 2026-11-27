# Third-Party Notices & Attribution

This repository contains original code (`Apache-2.0`, `LICENSE`) and manuscript/documentation (`CC-BY-4.0`, `LICENSE-DOCS`) by Alexander Stephen Donahue, together with the following vendored third-party components under `third_party/` (all used exclusively for auxiliary `numerical_approximation` companions and explicitly excluded from the zero-Mathlib Lean 4 proof boundary):

## 1. `tsotchke/quantum_geometric_tensor` (QGTL)

- **Location:** `third_party/qgtl/`
- **Upstream Repository:** <https://github.com/tsotchke/quantum_geometric_tensor>
- **Pinned Commit:** `770994aa`
- **License:** MIT License (see `third_party/qgtl/LICENSE` if present; upstream MIT)
- **Usage:** Differential geometry Fubini-Study metric and Berry curvature C kernels linked into `native/c/tsotchke_quantum_bridge.c` (`epistemic_tier: numerical_approximation`).

## 2. `tsotchke/quantum_rng` (QRNG)

- **Location:** `third_party/quantum_rng/`
- **Upstream Repository:** <https://github.com/tsotchke/quantum_rng>
- **License:** MIT License
- **Usage:** Seeded deterministic random stream compiled into `native/c/tsotchke_quantum_bridge.c` for 10,000-trial $\mathbb{F}_8$ CSS and $E_6$ symplectic stress checks (`epistemic_tier: numerical_approximation`).

## 3. `tsotchke/moonlab` (Moonlab WASM v1.2.1)

- **Location:** `third_party/moonlab/`
- **Upstream Repository:** <https://github.com/tsotchke/moonlab>
- **Version:** `1.2.1`
- **License:** MIT License
- **Usage:** 3-qubit state-vector quantum simulator WASM binary executed by `scripts/run_moonlab_e6.mjs` to cross-check the 9-gate and 8-gate $E_6$ Clifford circuits (`epistemic_tier: numerical_approximation`).

## 4. Language Toolchains & Build Dependencies

- **Lean 4.35.0** (`Apache-2.0`), zero Mathlib dependencies.
- **Python packages** pinned in `requirements.lock.txt` (`pytest`, `hypothesis`, `matplotlib`, `numpy`, `ruff`, `mypy`, `pyyaml`, `jsonschema`, `opentimestamps`, `asn1crypto`).
- **Rust crate (`native/rust/`)**: Zero external crate dependencies (`std` only, `#![forbid(unsafe_code)]`).
- **Zig (`native/zig/`)**: Standard library only (`std`).
- **Eshkol / R7RS Scheme (`eshkol/`)**: Original self-contained R7RS Scheme program inspired by the Eshkol dual-number AD paradigm (`Apache-2.0`).
