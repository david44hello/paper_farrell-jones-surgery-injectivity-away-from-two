# Cryptographic Timestamp Proof — paper_farrell-jones-surgery-injectivity-away-from-two (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_farrell-jones-surgery-injectivity-away-from-two (v3)`
- **Proof Package Generated:** `2026-12-24 14:00:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `85aab3f0e69c8032bb7fd2097537d11f29c16d035ae13e1cca82469a48b77ddb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 14:00:17 UTC** (signed by DigiCert, serial `0x69E1E4F56162A9C0901295320F5855DF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 14:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `farrell_jones_surgery_injectivity_away_from_two_v3.pdf` | 424,243 | `d59a70519b4c25b7ddab90ce9e4472430d04ec52bd98a4a1a777176c8b580791` |
| `farrell_jones_surgery_injectivity_away_from_two_v3.tex` | 51,503 | `44dca3022f064b7032548bfad3941d259a46045b6a62a8794141b0655d850337` |
| `farrell_jones_surgery_injectivity_away_from_two_v3_source.zip` | 19,124 | `bfbfd4fddef0d273dc07fe243d01d8811fb3a9ab209d139dd20ca89c53918999` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `85aab3f0e69c8032bb7fd2097537d11f29c16d035ae13e1cca82469a48b77ddb`) at **`2026-12-24 14:00:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `farrell_jones_surgery_injectivity_away_from_two_v3.pdf.tsr` certifies `farrell_jones_surgery_injectivity_away_from_two_v3.pdf` (SHA-256 `d59a70519b4c25b7ddab90ce9e4472430d04ec52bd98a4a1a777176c8b580791`) at **`2026-12-24 14:00:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `85aab3f0e69c8032bb7fd2097537d11f29c16d035ae13e1cca82469a48b77ddb`) — **Pending Bitcoin confirmation — submitted 2026-12-24 14:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `farrell_jones_surgery_injectivity_away_from_two_v3.pdf.ots` certifies `farrell_jones_surgery_injectivity_away_from_two_v3.pdf` (SHA-256 `d59a70519b4c25b7ddab90ce9e4472430d04ec52bd98a4a1a777176c8b580791`) — **Pending Bitcoin confirmation — submitted 2026-12-24 14:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25603144
- **GitHub:** https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25603144`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `farrell_jones_surgery_injectivity_away_from_two_v3.pdf` and `farrell_jones_surgery_injectivity_away_from_two_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
