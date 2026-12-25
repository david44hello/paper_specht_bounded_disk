# Cryptographic Timestamp Proof — paper_specht_bounded_disk (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_specht_bounded_disk (v1)`
- **Proof Package Generated:** `2026-12-25 11:50:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `66505ff3c2f6798e9cdcb8e083d3f2b5ad3f91fc0f906841a05848ab2fb01cf3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 11:50:21 UTC** (signed by DigiCert, serial `0x2BD9BCE314C97D72DBDA951588B596F9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 11:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `specht_bounded_disk_v1.pdf` | 564,516 | `8660927cfd027785c0879495f8be513e321c27e4b5a6e591d927f8703360a1f1` |
| `specht_bounded_disk_v1.tex` | 61,590 | `a1f9b80b15ac351d0a8ee82c73d6cba4f1cb038abaa351c45688c08d1049edc2` |
| `specht_bounded_disk_v1_source.zip` | 19,665 | `dc8150e46029d5cce459db6d9778f9f2e07d2960f40c6352b6fc5debac79b0fc` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `66505ff3c2f6798e9cdcb8e083d3f2b5ad3f91fc0f906841a05848ab2fb01cf3`) at **`2026-12-25 11:50:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `specht_bounded_disk_v1.pdf.tsr` certifies `specht_bounded_disk_v1.pdf` (SHA-256 `8660927cfd027785c0879495f8be513e321c27e4b5a6e591d927f8703360a1f1`) at **`2026-12-25 11:50:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `66505ff3c2f6798e9cdcb8e083d3f2b5ad3f91fc0f906841a05848ab2fb01cf3`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `specht_bounded_disk_v1.pdf.ots` certifies `specht_bounded_disk_v1.pdf` (SHA-256 `8660927cfd027785c0879495f8be513e321c27e4b5a6e591d927f8703360a1f1`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25627841
- **GitHub:** https://github.com/david44hello/paper_specht_bounded_disk/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25627841`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_specht_bounded_disk/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_specht_bounded_disk`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_specht_bounded_disk (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `specht_bounded_disk_v1.pdf` and `specht_bounded_disk_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
