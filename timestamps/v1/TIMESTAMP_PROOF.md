# Cryptographic Timestamp Proof — paper_farrell-jones-surgery-injectivity-away-from-two (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_farrell-jones-surgery-injectivity-away-from-two (v1)`
- **Proof Package Generated:** `2026-12-20 03:45:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6a4fa0771d00b9476c019cbcef30e4d7583041088a912323bdb71093c85d9da6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 03:45:23 UTC** (signed by DigiCert, serial `0x67995E380663C9DC9D2D0FB6169F53BC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980874 at 2026-12-20 04:17:55 UTC** (block hash `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 409 | `06e12fc28508e14f4b71c07bf8dc763ddc38f905a89ea07a68f1df9f576e5991` |
| `farrell_jones_surgery_injectivity_away_from_two_v1.pdf` | 442,806 | `6e50cd8562addb0876aae8907a3052b7381c98ed289d5465ee96dc9598bcbc10` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6a4fa0771d00b9476c019cbcef30e4d7583041088a912323bdb71093c85d9da6`) at **`2026-12-20 03:45:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `farrell_jones_surgery_injectivity_away_from_two_v1.pdf.tsr` certifies `farrell_jones_surgery_injectivity_away_from_two_v1.pdf` (SHA-256 `6e50cd8562addb0876aae8907a3052b7381c98ed289d5465ee96dc9598bcbc10`) at **`2026-12-20 03:45:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6a4fa0771d00b9476c019cbcef30e4d7583041088a912323bdb71093c85d9da6`) — **Confirmed in Bitcoin block #980874 at `2026-12-20 04:17:55 UTC`** (block `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`).
- **OpenTimestamps (`.ots`):** `farrell_jones_surgery_injectivity_away_from_two_v1.pdf.ots` certifies `farrell_jones_surgery_injectivity_away_from_two_v1.pdf` (SHA-256 `6e50cd8562addb0876aae8907a3052b7381c98ed289d5465ee96dc9598bcbc10`) — **Confirmed in Bitcoin block #980874 at `2026-12-20 04:17:55 UTC`** (block `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_farrell-jones-surgery-injectivity-away-from-two`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_farrell-jones-surgery-injectivity-away-from-two (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `farrell_jones_surgery_injectivity_away_from_two_v1.pdf` and `farrell_jones_surgery_injectivity_away_from_two_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
