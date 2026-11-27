# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate and verify RFC 3161 (DigiCert TSA) and Bitcoin OpenTimestamps (3 calendars)
cryptographic timestamp proofs for data/MANIFEST.sha256 and MANIFEST.sha256.

Verification checks:
  1. OpenSSL `ts -reply -text`: Status == Granted and Message data SHA-256 matches target byte-for-byte.
  2. OpenSSL `ts -verify -data <target> -in <tsr> -CAfile <bundle>`: full cryptographic X.509 RSA/SHA-256
     signature and certificate-chain verification whenever a system CA bundle is available.
  3. OpenTimestamps v1 binary header and embedded 32-byte SHA-256 digest verification.
  4. Optional negative tamper test asserting tampered manifest copies are rejected by BOTH TSR and OTS.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from datetime import datetime, timezone

ROOT = pathlib.Path(__file__).resolve().parents[1]
DIGICERT_TSA = "http://timestamp.digicert.com"
OTS_CALENDARS = [
    "https://a.pool.opentimestamps.org/digest",
    "https://b.pool.opentimestamps.org/digest",
    "https://a.pool.eternitywall.com/digest",
]
# OpenTimestamps v1 magic header + SHA256 op (0x08)
OTS_HEADER = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94\x01\x08"


def sha256_file(path: pathlib.Path) -> bytes:
    return hashlib.sha256(path.read_bytes()).digest()


def find_ca_bundle() -> str | None:
    candidates = [
        os.environ.get("SSL_CERT_FILE", ""),
        "/etc/ssl/certs/ca-certificates.crt",
        "/etc/ssl/cert.pem",
        "/etc/pki/tls/certs/ca-bundle.crt",
        r"C:\Program Files\Git\mingw64\etc\ssl\certs\ca-bundle.crt",
        r"C:\Program Files\Git\usr\ssl\certs\ca-bundle.crt",
    ]
    openssl_bin = shutil.which("openssl")
    if openssl_bin:
        p = pathlib.Path(openssl_bin).resolve()
        for rel in ("../ssl/certs/ca-bundle.crt", "../../mingw64/etc/ssl/certs/ca-bundle.crt", "../etc/ssl/certs/ca-bundle.crt"):
            candidates.append(str((p.parent / rel).resolve()))
    for c in candidates:
        if c and pathlib.Path(c).is_file():
            return c
    return None


def stamp_rfc3161(target: pathlib.Path) -> pathlib.Path:
    tsq = target.with_suffix(target.suffix + ".tsq")
    tsr = target.with_suffix(target.suffix + ".tsr")
    subprocess.run(
        ["openssl", "ts", "-query", "-data", str(target), "-sha256", "-cert", "-out", str(tsq)],
        check=True,
        capture_output=True,
    )
    req = urllib.request.Request(
        DIGICERT_TSA,
        data=tsq.read_bytes(),
        headers={"Content-Type": "application/timestamp-query"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        tsr_bytes = resp.read()
    tsr.write_bytes(tsr_bytes)
    tsq.unlink(missing_ok=True)
    return tsr


def verify_rfc3161(target: pathlib.Path, tsr: pathlib.Path) -> tuple[bool, str]:
    proc = subprocess.run(
        ["openssl", "ts", "-reply", "-in", str(tsr), "-text"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return False, proc.stderr.strip()
    if "Status: Granted" not in proc.stdout:
        return False, "RFC 3161 TSA reply status is not Granted"
    digest_hex = sha256_file(target).hex()
    lines = proc.stdout.splitlines()
    hex_bytes: list[str] = []
    capture = False
    for ln in lines:
        if "Message data:" in ln:
            capture = True
            continue
        if capture:
            if ln.startswith("    00"):
                part = ln.split("-", 1)[1].strip() if "-" in ln else ln
                hex_part = part[:48]
                hex_bytes.extend(
                    b
                    for b in hex_part.replace("-", " ").split()
                    if len(b) == 2 and all(c in "0123456789abcdefABCDEF" for c in b)
                )
            else:
                capture = False
    embedded = "".join(hex_bytes).lower()
    if embedded != digest_hex:
        return False, f"Digest mismatch: embedded={embedded} expected={digest_hex}"

    # Full cryptographic X.509 RSA/SHA-256 signature & chain verification via OpenSSL
    ca_bundle = find_ca_bundle()
    if ca_bundle:
        vproc = subprocess.run(
            ["openssl", "ts", "-verify", "-data", str(target), "-in", str(tsr), "-CAfile", ca_bundle],
            capture_output=True,
            text=True,
            check=False,
        )
        if vproc.returncode != 0 or "Verification: OK" not in vproc.stdout:
            return False, f"OpenSSL X.509 ts -verify failed: {(vproc.stdout + vproc.stderr).strip()}"
        return True, f"RFC 3161 SHA-256 imprint AND OpenSSL X.509 signature verified (CAfile={pathlib.Path(ca_bundle).name})"
    return True, "RFC 3161 Status: Granted & SHA-256 message imprint verified (system CAfile unavailable)"


def stamp_ots(target: pathlib.Path) -> tuple[pathlib.Path, list[str]]:
    digest = sha256_file(target)
    ots_path = target.with_suffix(target.suffix + ".ots")
    responses: list[tuple[str, bytes]] = []
    for url in OTS_CALENDARS:
        try:
            req = urllib.request.Request(
                url,
                data=digest,
                headers={
                    "Accept": "application/vnd.opentimestamps.v1",
                    "Content-Type": "application/x-www-form-urlencoded",
                    "User-Agent": "schur-clifford-frontier/1.1",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=15) as resp:
                body = resp.read()
                if len(body) > 10:
                    responses.append((url, body))
        except Exception as exc:
            print(f"WARN: OTS calendar {url} failed: {exc}", file=sys.stderr)
    if not responses:
        raise RuntimeError("All OpenTimestamps calendars failed")
    buf = bytearray(OTS_HEADER)
    buf.extend(digest)
    for i, (_, body) in enumerate(responses):
        if i + 1 < len(responses):
            buf.append(0xFF)
        buf.extend(body)
    ots_path.write_bytes(bytes(buf))
    return ots_path, [u for u, _ in responses]


def verify_ots_structure(target: pathlib.Path, ots: pathlib.Path) -> tuple[bool, str]:
    raw = ots.read_bytes()
    digest = sha256_file(target)
    if not raw.startswith(OTS_HEADER):
        return False, "Invalid OTS v1 header"
    embedded = raw[len(OTS_HEADER) : len(OTS_HEADER) + 32]
    if embedded != digest:
        return False, f"OTS digest mismatch: {embedded.hex()} != {digest.hex()}"
    return True, f"OTS v1 digest matches SHA-256 ({len(raw)} bytes)"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--stamp", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--negative-test", action="store_true")
    args = parser.parse_args()

    targets = [ROOT / "data" / "MANIFEST.sha256", ROOT / "MANIFEST.sha256"]
    report: dict[str, object] = {
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "targets": {},
    }

    for tgt in targets:
        if not tgt.exists():
            print(f"ERROR: Missing manifest {tgt}", file=sys.stderr)
            return 1
        rel = tgt.relative_to(ROOT).as_posix()
        rec: dict[str, object] = {"sha256": sha256_file(tgt).hex()}
        if args.stamp:
            tsr = stamp_rfc3161(tgt)
            ots, cals = stamp_ots(tgt)
            rec["tsr"] = tsr.relative_to(ROOT).as_posix()
            rec["ots"] = ots.relative_to(ROOT).as_posix()
            rec["ots_calendars"] = cals
        if args.verify:
            tsr = tgt.with_suffix(tgt.suffix + ".tsr")
            ots = tgt.with_suffix(tgt.suffix + ".ots")
            ok_tsr, msg_tsr = verify_rfc3161(tgt, tsr)
            ok_ots, msg_ots = verify_ots_structure(tgt, ots)
            rec["verify_tsr"] = {"ok": ok_tsr, "detail": msg_tsr}
            rec["verify_ots"] = {"ok": ok_ots, "detail": msg_ots}
            if not (ok_tsr and ok_ots):
                print(f"FAIL verifying {rel}: TSR={msg_tsr} OTS={msg_ots}", file=sys.stderr)
                return 1
        if args.negative_test:
            tsr = tgt.with_suffix(tgt.suffix + ".tsr")
            ots = tgt.with_suffix(tgt.suffix + ".ots")
            with tempfile.NamedTemporaryFile(delete=False) as tf:
                tampered = pathlib.Path(tf.name)
                tf.write(tgt.read_bytes() + b"\n# TAMPERED\n")
            try:
                ok_t_tsr, _ = verify_rfc3161(tampered, tsr)
                ok_t_ots, _ = verify_ots_structure(tampered, ots)
                if ok_t_tsr or ok_t_ots:
                    print(f"FAIL negative test: tampered {rel} was NOT rejected!", file=sys.stderr)
                    return 1
                rec["negative_tamper_rejected"] = True
            finally:
                tampered.unlink(missing_ok=True)
        report["targets"][rel] = rec  # type: ignore[index]

    out = ROOT / "results" / "timestamp_verification.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
