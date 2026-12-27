# Cryptographic Timestamp Proof — paper_farrell-jones-surgery-injectivity-away-from-two (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_farrell-jones-surgery-injectivity-away-from-two (v4)`
- **Proof Package Generated:** `2026-12-27 09:00:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b1b83dd1984b92e25d3ee5f38dd7f9d5caa2f884f70a7c88eb6552f00d17595b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:00:22 UTC** (signed by DigiCert, serial `0x06021E30826D416C8339663681FB20CC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `farrell_jones_surgery_injectivity_away_from_two_v4.pdf` | 449,083 | `0b502c8efe5697dc4fdae69ca6c423023a1c5a49709318888207abcaa0bdb0d4` |
| `farrell_jones_surgery_injectivity_away_from_two_v4.tex` | 51,958 | `3ee6055bd48cfbdcfa57a640ce6184de457e5f66d7352bfef5cd97c4b8c716ec` |
| `farrell_jones_surgery_injectivity_away_from_two_v4_source.zip` | 19,236 | `cd816ba8faa5bd226eb6913549929e7dc4f88f346482ae73950f9d5bb5e87182` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b1b83dd1984b92e25d3ee5f38dd7f9d5caa2f884f70a7c88eb6552f00d17595b`) at **`2026-12-27 09:00:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `farrell_jones_surgery_injectivity_away_from_two_v4.pdf.tsr` certifies `farrell_jones_surgery_injectivity_away_from_two_v4.pdf` (SHA-256 `0b502c8efe5697dc4fdae69ca6c423023a1c5a49709318888207abcaa0bdb0d4`) at **`2026-12-27 09:00:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b1b83dd1984b92e25d3ee5f38dd7f9d5caa2f884f70a7c88eb6552f00d17595b`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `farrell_jones_surgery_injectivity_away_from_two_v4.pdf.ots` certifies `farrell_jones_surgery_injectivity_away_from_two_v4.pdf` (SHA-256 `0b502c8efe5697dc4fdae69ca6c423023a1c5a49709318888207abcaa0bdb0d4`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679946
- **GitHub:** https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679946`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_farrell-jones-surgery-injectivity-away-from-two (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `farrell_jones_surgery_injectivity_away_from_two_v4.pdf` and `farrell_jones_surgery_injectivity_away_from_two_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
