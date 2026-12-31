# Specht's (1965) Hermite Strip Problem Is Fully Resolved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/RNDMK.BTBCT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25838160  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627840  
**Hexagon Math:** https://hexagonmath.org/2612.08014

## Abstract

Take a polynomial P of degree r and add to it s Hermite polynomials of higher degrees, with arbitrary complex coefficients. In 1965 Wilhelm Specht asked whether at least r zeros of the sum always lie in a horizontal strip around the real axis whose width depends only on P and s. We prove that the answer is yes. At least r zeros even lie in a disk around 0, with an explicit radius that grows linearly in s. As s → ∞, the smallest half-width of the strip and the smallest radius of the disk, divided by s, converge, and we find both limits for every P. For P(z) = 1 + 2z they are 1/4 and 1/2. For added powers of z, Montel asked for the best radius in 1923, and we find how it grows with s. The disk exists for the Laguerre polynomials, too, and for the Jacobi polynomials, where it is due to Schmeisser, we obtain a new proof.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_specht_bounded_disk/tree/main/lean (partial Lean 4 coverage for version 3: all 7 compared statements from versions 1 and 2 are checked with lake comparator and nanoda 0.4.32). Theorem 1.1 (SpechtDisk.thm_1_1_bochner_disk), Corollary 1.2 for Hermite (including the quadrinomial specialization), generalized Laguerre (alpha > -1), and Jacobi (alpha, beta > -1) polynomials (cor_1_2_hermite, cor_1_2_hermite_quadrinomial, cor_1_2_laguerre, cor_1_2_jacobi), Theorem 1.4 (thm_1_4_hermite_local), and Corollary 1.5 (cor_1_5_real_zero) remain unchanged word for word in version 3 and are proved unconditionally in the library (checked against RegistryChallenge.lean via comparator.json) from Lean's three standard axioms alone, with no external theorem assumptions, no custom axioms, and no native_decide. Not formalized (added in version 3): Theorem 1.7 (explicit radius, linear in s, and a lower bound of the same order in s, Section 3 and Appendix B), Theorem 1.8 (the regions for large s, Section 4) and Corollary 1.9 (exact asymptotic constants for the strip and the disk for every polynomial P, Section 4), Theorem 1.10 (the corresponding regions and exact constants for powers of z, Section 4), Theorem 1.11 and Corollary 1.12 (zeros near real points with a quantitative rate and support dichotomy, Section 3), and the linear radius R = C(s + 1) and the two asymptotic limits in Theorem A (only the existence of a bounded disk in Theorem A follows from Theorem 1.1 and Corollary 1.2(i)). Also not formalized: the historical summary remarks, Figures 1-3, Table 1, Remarks 1.3, 1.6, and A.4, and Section 5 (Open Question 5.1 and Conjecture 5.2).

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_specht_bounded_disk/

## Contents

- `paper/specht_bounded_disk_v3.pdf`: the paper (v3, 31 pages).
- `paper/specht_bounded_disk_v3.tex`: its LaTeX source.
- `paper/figures/fig1_regions.pdf, paper/figures/fig2_growth.pdf, paper/figures/fig3_cancellation.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files (`lean/`, prior to `v3`): Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0 (preserved; see `LICENSE-APACHE`).
- New files added from `v3` on (`lean/README.md`) and revised repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:50:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:20:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981597** (`2026-12-25 20:43:43 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 15:50:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982484** (`2026-12-31 16:38:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
