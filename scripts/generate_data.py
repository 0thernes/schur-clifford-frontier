# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate all canonical data artifacts in data/ and results/ from exact engines.

All primary mathematical certificates are exact finite-field / integer computations.
Continuous QGTL, Moonlab WASM, and Eshkol AD diagnostics are explicitly tagged
with `"epistemic_tier": "numerical_approximation"`.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT))

from reference.oracle import oracle_verify_all  # noqa: E402
from schur_clifford.engine import verify_all_pillars  # noqa: E402


def canonical_bytes(obj: dict[str, Any]) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def run_capture(cmd: list[str], cwd: pathlib.Path) -> str:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=True)
    return proc.stdout.strip()


def main() -> int:
    (ROOT / "data").mkdir(parents=True, exist_ok=True)
    (ROOT / "results").mkdir(parents=True, exist_ok=True)

    py_res = verify_all_pillars()
    oracle_res = oracle_verify_all()

    py_bytes = canonical_bytes(py_res)
    oracle_bytes = canonical_bytes(oracle_res)
    py_sha = sha256_hex(py_bytes)
    oracle_sha = sha256_hex(oracle_bytes)
    if py_sha != oracle_sha:
        raise RuntimeError(f"Python vs Oracle digest mismatch: {py_sha} != {oracle_sha}")

    # Write canonical certificate payload
    (ROOT / "data" / "canonical_certificates.json").write_bytes(
        (json.dumps(py_res, indent=2, sort_keys=True) + "\n").encode("utf-8")
    )
    (ROOT / "results" / "canonical_digest.json").write_bytes(
        (
            json.dumps(
                {
                    "epistemic_tier": "exact_finite_algebraic_computation",
                    "canonical_sha256": py_sha,
                    "canonical_bytes_len": len(py_bytes),
                    "engines_verified": {
                        "python_engine": py_sha,
                        "independent_naive_oracle": oracle_sha,
                    },
                },
                indent=2,
                sort_keys=True,
            )
            + "\n"
        ).encode("utf-8")
    )

    # Run native engines if built
    ext = ".exe" if sys.platform == "win32" else ""
    native_bins = {
        "c11_x86_64_asm": [str(ROOT / "native" / "c" / f"clifford_ceiling_c11{ext}"), "--json"],
        "cpp20": [str(ROOT / "native" / "cpp" / f"schur_tensor_cpp20{ext}")],
        "rust_safe": [str(ROOT / "native" / "rust" / "target" / "release" / f"schur-clifford-rs{ext}")],
        "zig_0_17": [str(ROOT / "native" / "zig" / f"schur_verifier_zig{ext}")],
    }

    digest_map: dict[str, str] = {
        "python_engine": py_sha,
        "independent_naive_oracle": oracle_sha,
    }
    for name, cmd in native_bins.items():
        exe = pathlib.Path(cmd[0])
        if exe.exists():
            out = run_capture(cmd, exe.parent)
            d = sha256_hex(out.encode("utf-8"))
            if d != py_sha:
                raise RuntimeError(f"Digest mismatch for {name}: {d} != {py_sha}")
            digest_map[name] = d

    # Tsotchke QGTL + QRNG bridge, Moonlab WASM, and Eshkol AD (numerical_approximation)
    aux: dict[str, Any] = {}
    bridge = ROOT / "native" / "c" / f"tsotchke_quantum_bridge{ext}"
    if bridge.exists():
        aux["tsotchke_qgtl_qrng"] = json.loads(run_capture([str(bridge)], bridge.parent))
    moonlab_script = ROOT / "scripts" / "run_moonlab_e6.mjs"
    if moonlab_script.exists():
        aux["moonlab_wasm_e6"] = json.loads(run_capture(["node", str(moonlab_script)], ROOT))
    eshkol_script = ROOT / "eshkol" / "run_eshkol_ad.mjs"
    if eshkol_script.exists():
        aux["eshkol_r7rs_ad"] = json.loads(run_capture(["node", str(eshkol_script)], ROOT))

    # Write cross-language verification summary
    summary = {
        "canonical_sha256": py_sha,
        "exact_engines_count": len(digest_map),
        "exact_engines_all_identical": len(set(digest_map.values())) == 1,
        "exact_engine_digests": digest_map,
        "auxiliary_numerical_checks": aux,
    }
    (ROOT / "results" / "cross_language_verification.json").write_bytes(
        (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8")
    )
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
