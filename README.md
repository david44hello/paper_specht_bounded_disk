# Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/RNDMK.BTBCT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25639620  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627840

## Abstract

We resolve Wilhelm Specht's 1965 general (r,s) zero-location problem for Hermite and Laguerre polynomial expansions, establishing a uniform bounded disk for arbitrary fixed sparsity s ≥ 1 and arbitrary complex coefficients that complements all prior single-term strip bounds. Specifically, let {e_ℓ}_{ℓ ≥ 0} be any sequence of real polynomials with deg e_ℓ = ℓ satisfying a second-order Sturm–Liouville differential equation T e_ℓ = -λ_ℓ e_ℓ, where T = A(z) d²/dz² + B_1(z) d/dz has real polynomial coefficients, A(x) > 0 on some nonempty real interval, and the eigenvalues 0 ≤ λ_0 < λ_1 < … → ∞ have a uniform positive spectral gap inf_ℓ (λ_{ℓ+1} - λ_ℓ) > 0. We prove, without computing individual polynomial asymptotics, that for fixed D ≥ 1, B ≥ 0, and s ≥ 0, there exists a finite radius R such that every monic polynomial p of degree 1 ≤ r ≤ D with all roots in |z| ≤ B, perturbed by at most s higher basis polynomials with arbitrary complex coefficients, retains at least r zeros in |z| < R counted with multiplicity. This settles the (r,s) bounded-disk problem for Hermite polynomials H_ℓ and generalized Laguerre polynomials L_ℓ^(α) (α > -1) for all r, s ≥ 1, explains conceptually why these bases escape Schmeisser's 1972 s = 2 counterexample for general real-rooted systems, and provides a new unified, asymptotics-free proof of Schmeisser's 1967/1972 bounded-disk theorem for Jacobi polynomials P_ℓ^(α,β) (α, β > -1). For sparse Hermite perturbations, we also establish a real-center localization theorem: if p has at least j zeros in |z - x| ≤ R_0 (x ∈ ℝ), then p(z) + Σ_{a=1}^t c_a H_{n_a}(z) (t ≤ s) retains at least j zeros in |z - x| < R_1 for every R_1 > R_0 once n_1 is sufficiently large, uniformly over fixed (D, B, s, x, R_0, R_1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_specht_bounded_disk/tree/main/lean (all 7 compared main theorems and corollaries are checked with lake comparator and nanoda 0.4.32). Theorem 1.1 (SpechtDisk.thm_1_1_bochner_disk), Corollary 1.2 for Hermite (including the quadrinomial specialization), generalized Laguerre (alpha > -1), and Jacobi (alpha, beta > -1) polynomials (cor_1_2_hermite, cor_1_2_hermite_quadrinomial, cor_1_2_laguerre, cor_1_2_jacobi), Theorem 1.4 (thm_1_4_hermite_local), and Corollary 1.5 (cor_1_5_real_zero) are proved unconditionally in the library (checked against RegistryChallenge.lean via comparator.json) from Lean's three standard axioms alone, with no external theorem assumptions, no custom axioms, and no native_decide. Not formalized: the historical summary remarks and Table 1, Remarks 1.3, 1.6, and 3.4, and the open problems of Section 4.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_specht_bounded_disk/

## Contents

- `paper/specht_bounded_disk_v2.pdf`: the paper (v2, 14 pages).
- `paper/specht_bounded_disk_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:50:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_specht_bounded_disk/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:20:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981597** (`2026-12-25 20:43:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
