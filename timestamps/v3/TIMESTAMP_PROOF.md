# Cryptographic Timestamp Proof — paper_specht_bounded_disk (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_specht_bounded_disk (v3)`
- **Proof Package Generated:** `2026-12-31 15:50:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fd1e3b1095ecd8349d77a4f0425d6636de780bbc58aa5c8d5edf4b93574795b9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-31 15:50:07 UTC** (signed by DigiCert, serial `0x04245353C69F799E200B920B1E592783`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-31 15:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `specht_bounded_disk_v3.pdf` | 1,458,870 | `f782e3ac6455a1d3b16fefabc48d788c915113646fb3e8bf75e4b1b6fbe9216a` |
| `specht_bounded_disk_v3.tex` | 128,456 | `7c762644f48e33bdee87ea125c75b41920a039bead0cd0926194984fe4f13fd5` |
| `specht_bounded_disk_v3_source.zip` | 1,876,822 | `224f63cdb1bf063622ccd95fc1e9ec9a986f97a28f652ee504889d6ab28c8015` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fd1e3b1095ecd8349d77a4f0425d6636de780bbc58aa5c8d5edf4b93574795b9`) at **`2026-12-31 15:50:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `specht_bounded_disk_v3.pdf.tsr` certifies `specht_bounded_disk_v3.pdf` (SHA-256 `f782e3ac6455a1d3b16fefabc48d788c915113646fb3e8bf75e4b1b6fbe9216a`) at **`2026-12-31 15:50:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fd1e3b1095ecd8349d77a4f0425d6636de780bbc58aa5c8d5edf4b93574795b9`) — **Pending Bitcoin confirmation — submitted 2026-12-31 15:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `specht_bounded_disk_v3.pdf.ots` certifies `specht_bounded_disk_v3.pdf` (SHA-256 `f782e3ac6455a1d3b16fefabc48d788c915113646fb3e8bf75e4b1b6fbe9216a`) — **Pending Bitcoin confirmation — submitted 2026-12-31 15:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25838160
- **GitHub:** https://github.com/david44hello/paper_specht_bounded_disk/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25838160`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_specht_bounded_disk/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_specht_bounded_disk`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_specht_bounded_disk (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `specht_bounded_disk_v3.pdf` and `specht_bounded_disk_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
