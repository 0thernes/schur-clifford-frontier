# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate LF-normalized SHA-256 manifests:
  - data/MANIFEST.sha256 (all canonical data, certificates, figures, and verification outputs)
  - MANIFEST.sha256      (full frozen release manifest covering Lean proofs, engines, paper, data)
  - CHECKSUMS.sha256     (release artifact checksums)
"""

from __future__ import annotations

import hashlib
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]


BINARY_SUFFIXES = {".pdf", ".gz", ".png", ".wasm", ".tsr", ".ots"}


def sha256_file(path: pathlib.Path) -> str:
    raw = path.read_bytes()
    if path.suffix.lower() not in BINARY_SUFFIXES and b"\r\n" in raw:
        raise RuntimeError(
            f"CRLF detected in manifest target {path}; normalize to LF before generating manifests."
        )
    return hashlib.sha256(raw).hexdigest()


def write_manifest(out_path: pathlib.Path, paths: list[pathlib.Path], rel_to: pathlib.Path) -> None:
    lines: list[str] = []
    for p in sorted(paths, key=lambda x: x.relative_to(rel_to).as_posix()):
        if p.is_file():
            rel = p.relative_to(rel_to).as_posix()
            lines.append(f"{sha256_file(p)}  {rel}")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
    print(f"Wrote {out_path.relative_to(ROOT).as_posix()} ({len(lines)} entries)")


def main() -> int:
    data_files = [
        p
        for p in [
            ROOT / "data" / "canonical_certificates.json",
            ROOT / "results" / "canonical_digest.json",
            ROOT / "results" / "cross_language_verification.json",
            ROOT / "results" / "lean_axioms.txt",
            ROOT / "results" / "citation_audit.json",
        ]
        if p.exists()
    ]
    write_manifest(ROOT / "data" / "MANIFEST.sha256", data_files, ROOT)

    all_frozen: list[pathlib.Path] = []
    for pattern in (
        "lean/*.lean",
        "lean/SchurClifford/*.lean",
        "lean/comparator.json",
        "lean/lakefile.toml",
        "lean/lean-toolchain",
        "lean/lake-manifest.json",
        "src/schur_clifford/*.py",
        "reference/*.py",
        "native/asm/*.asm",
        "native/c/*.c",
        "native/c/Makefile",
        "native/cpp/*.cpp",
        "native/rust/Cargo.toml",
        "native/rust/Cargo.lock",
        "native/rust/src/*.rs",
        "native/zig/*.zig",
        "eshkol/*",
        "paper/main.tex",
        "paper/references.bib",
        "paper/figures/*.pdf",
        "dist/*.pdf",
        "dist/*.tar.gz",
        "data/canonical_certificates.json",
        "results/canonical_digest.json",
        "results/cross_language_verification.json",
        "results/lean_axioms.txt",
        "results/citation_audit.json",
    ):
        all_frozen.extend(ROOT.glob(pattern))
    # Deduplicate while preserving deterministic sort
    unique_frozen = sorted({p.resolve() for p in all_frozen if p.is_file()})
    write_manifest(ROOT / "MANIFEST.sha256", unique_frozen, ROOT)

    dist_files = [p for p in (ROOT / "dist").glob("*") if p.is_file()] if (ROOT / "dist").exists() else []
    dist_files.append(ROOT / "MANIFEST.sha256")
    dist_files.append(ROOT / "data" / "MANIFEST.sha256")
    write_manifest(ROOT / "CHECKSUMS.sha256", sorted({p.resolve() for p in dist_files if p.is_file()}), ROOT)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
