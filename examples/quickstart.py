# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Quickstart verification example comparing the canonical engine and naive oracle."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT))

from reference.oracle import oracle_canonical_digest  # noqa: E402
from schur_clifford.engine import verify_all_pillars  # noqa: E402


def main() -> None:
    cert = verify_all_pillars()
    raw = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(raw).hexdigest()
    oracle_digest = oracle_canonical_digest()

    print(f"Canonical engine SHA-256 : {digest}")
    print(f"Naive oracle SHA-256     : {oracle_digest}")
    print(f"Bit-for-bit match        : {digest == oracle_digest}")
    p3 = cert["pillar3_prime_power"]
    p4 = cert["pillar4_two_local"]
    p5 = cert["pillar5_galois"]
    print(
        f"Pillar III F8 [[12,4,2]] : classical={p3['gf8_12_4_2_classical_rank']}, "
        f"frobenius={p3['gf8_12_4_2_frob2_rank']}, "
        f"css_violations={p3['gf8_12_4_2_css_violations']}"
    )
    print(f"Pillar IV Q3* escaping   : {p4['q3_star_modes_escaping_2local']}/{p4['q3_star_logical_modes']}")
    print(
        f"Pillar V AGL(4,2) orbits : {p5['agl42_orbit_count']} "
        f"(sum={p5['agl42_orbit_size_sum']}), "
        f"E6 invariant Lagrangians={p5['e6_invariant_lagrangians']}/{p5['e6_total_lagrangians']}"
    )
    assert digest == oracle_digest, "Digest mismatch between canonical engine and naive oracle"


if __name__ == "__main__":
    main()
