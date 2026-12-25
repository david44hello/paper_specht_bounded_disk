# Cryptographic Timestamp Proof — paper_specht_bounded_disk (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_specht_bounded_disk (v2)`
- **Proof Package Generated:** `2026-12-25 20:20:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dae14f793e76892654b399434056f00708c1b27970f49f6f188728cdde41dc0f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 20:20:21 UTC** (signed by DigiCert, serial `0x2DAB0635EFBF16980A9FA52ECA23804C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 20:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `specht_bounded_disk_v2.pdf` | 564,882 | `6b8c83fcded4f8f6544d26e0e79035af362db7d20650475851ed1cecf6105383` |
| `specht_bounded_disk_v2.tex` | 62,021 | `829305bf776acecbfc6c97d56e5b84bcb2c5e2a7ab9ad69aa5bf3b30bfc8ab04` |
| `specht_bounded_disk_v2_source.zip` | 19,751 | `7e83713b6856c9d2c0dc1187238e79e12f93ba59739e6377c5756afecdf9cfbe` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dae14f793e76892654b399434056f00708c1b27970f49f6f188728cdde41dc0f`) at **`2026-12-25 20:20:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `specht_bounded_disk_v2.pdf.tsr` certifies `specht_bounded_disk_v2.pdf` (SHA-256 `6b8c83fcded4f8f6544d26e0e79035af362db7d20650475851ed1cecf6105383`) at **`2026-12-25 20:20:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dae14f793e76892654b399434056f00708c1b27970f49f6f188728cdde41dc0f`) — **Pending Bitcoin confirmation — submitted 2026-12-25 20:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `specht_bounded_disk_v2.pdf.ots` certifies `specht_bounded_disk_v2.pdf` (SHA-256 `6b8c83fcded4f8f6544d26e0e79035af362db7d20650475851ed1cecf6105383`) — **Pending Bitcoin confirmation — submitted 2026-12-25 20:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25639620
- **GitHub:** https://github.com/david44hello/paper_specht_bounded_disk/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25639620`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_specht_bounded_disk/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_specht_bounded_disk`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_specht_bounded_disk (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `specht_bounded_disk_v2.pdf` and `specht_bounded_disk_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
