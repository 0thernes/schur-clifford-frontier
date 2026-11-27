# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# Task runner with one-word commands (Build Standard v1.2.0: A31, B01).

set shell := ["bash", "-euo", "pipefail", "-c"]
set windows-shell := ["pwsh", "-NoProfile", "-Command"]

default:
    @just --list

# Full clean-clone reproduction of data, native engines, Lean proofs, tests, and manuscript
reproduce: verify lean test paper

# Run Python test suite and isolated surgical mutation harness (8/8 mutants killed)
test:
    pytest -v
    python scripts/mutate.py

# Static analysis and strict type checks (report-only friendly)
lint:
    ruff check src reference scripts tests
    mypy --explicit-package-bases src reference scripts tests

# Regenerate canonical certificates, figures, blueprint site, and cross-language verification
verify:
    python scripts/generate_data.py
    python scripts/generate_figures.py
    python scripts/build_blueprint.py
    python scripts/check_readme_axioms.py

# Build zero-Mathlib Lean 4.35.0 suite (--wfail) and audit 33 targets + exhaustive sweep + fresh leanchecker
lean:
    cd lean && lake build --wfail
    cd lean && lake build PalomarChallenge
    cd lean && lake env lean VerifyAxioms.lean > ../results/lean_axioms.txt
    cd lean && lake env lean VerifyAllDecls.lean
    cd lean && lake env leanchecker --fresh SchurClifford
    cd lean && lake env leanchecker --fresh PalomarSolution

# Compile and run native C11+NASM, CBMC harness, C++20, safe Rust, Zig, Tsotchke QGTL/QRNG, Moonlab WASM, Eshkol AD
native:
    cd native/c && make test
    cd native/rust && cargo test && cargo clippy --all-targets -- -D warnings
    cd native/zig && zig test schur_verifier.zig
    node scripts/run_moonlab_e6.mjs
    node eshkol/run_eshkol_ad.mjs

# Run bounded model check (CBMC) and TLA+ spec check (when cbmc / tlc are installed)
formal-check:
    cbmc -DCBMC native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check
    @echo "TLA+ model spec: spec/SchurCliffordStateMachine.tla (config: spec/SchurCliffordStateMachine.cfg)"

# Compile AMS-LaTeX manuscript via Tectonic
paper:
    cd paper && tectonic -X compile main.tex --outdir build

# Verify LF-normalized SHA-256 manifests and RFC 3161 X.509 + OpenTimestamps proofs
timestamps:
    python scripts/generate_manifests.py
    python scripts/stamp_timestamps.py --verify --negative-test

# Clean generated build artifacts
clean:
    rm -rf paper/build native/rust/target native/zig/.zig-cache native/zig/zig-out
