# Security Policy

## Scope

`schur-clifford-frontier` is an offline mathematical verification suite, Lean 4
proof library, native algebra engine collection (C11, x86-64 NASM, C++20, Rust,
Zig), and static blueprint site. It exposes no network services, handles no user
credentials, and processes no personal data.

Relevant security issues include:

- Proof-kernel soundness bypasses, hidden custom axioms, `sorry` smuggling, or
  statement-fidelity mismatches in `lean/`
- Memory safety bugs (buffer overflows, out-of-bounds reads/writes, undefined
  behavior) in `native/c/`, `native/asm/`, `native/cpp/`, or vendored `third_party/`
- Supply-chain or provenance tampering in CI workflows, manifests, or release artifacts
- XSS or script-injection issues in the static observatory (`site/`)

## Supported Versions

| Version | Supported |
| --- | --- |
| `1.0.x` | Yes |

## Reporting a Vulnerability

Please report security or soundness issues privately to `0_0@0thernes.art` with:

1. Affected file path and commit SHA or release tag
2. Minimal reproduction steps (input payload, Lean file, or compiler flags)
3. Observed vs. expected behavior

You will receive an acknowledgment within 72 hours. Confirmed soundness or
mathematical errors are additionally logged publicly in `ERRATA.md`.
