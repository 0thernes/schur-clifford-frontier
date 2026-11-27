# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact algebraic verification engine for the Schur-Clifford Frontier (Pillars I-V)."""

from schur_clifford.engine import (
    canonical_digest,
    canonical_json,
    verify_all_pillars,
)

__all__ = ["canonical_digest", "canonical_json", "verify_all_pillars"]
__version__ = "1.0.0"
