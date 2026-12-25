# Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/RNDMK.BTBCT  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25627841  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627840

## Abstract

We resolve Wilhelm Specht's 1965 general (r,s) zero-location problem for Hermite and Laguerre polynomial expansions, establishing a uniform bounded disk for arbitrary fixed sparsity s ≥ 1 and arbitrary complex coefficients that complements all prior single-term strip bounds. Specifically, let {e_ℓ}_{ℓ ≥ 0} be any sequence of real polynomials with deg e_ℓ = ℓ satisfying a second-order Sturm–Liouville differential equation T e_ℓ = -λ_ℓ e_ℓ, where T = A(z) d²/dz² + B_1(z) d/dz has real polynomial coefficients, A(x) > 0 on some nonempty real interval, and the eigenvalues 0 ≤ λ_0 < λ_1 < … → ∞ have a uniform positive spectral gap inf_ℓ (λ_{ℓ+1} - λ_ℓ) > 0. We prove, without computing individual polynomial asymptotics, that for fixed D ≥ 1, B ≥ 0, and s ≥ 0, there exists a finite radius R such that every monic polynomial p of degree 1 ≤ r ≤ D with all roots in |z| ≤ B, perturbed by at most s higher basis polynomials with arbitrary complex coefficients, retains at least r zeros in |z| < R counted with multiplicity. This settles the (r,s) bounded-disk problem for Hermite polynomials H_ℓ and generalized Laguerre polynomials L_ℓ^(α) (α > -1) for all r, s ≥ 1, explains conceptually why these bases escape Schmeisser's 1972 s = 2 counterexample for general real-rooted systems, and provides a new unified, asymptotics-free proof of Schmeisser's 1967/1972 bounded-disk theorem for Jacobi polynomials P_ℓ^(α,β) (α, β > -1). For sparse Hermite perturbations, we also establish a real-center localization theorem: if p has at least j zeros in |z - x| ≤ R_0 (x ∈ ℝ), then p(z) + Σ_{a=1}^t c_a H_{n_a}(z) (t ≤ s) retains at least j zeros in |z - x| < R_1 for every R_1 > R_0 once n_1 is sufficiently large, uniformly over fixed (D, B, s, x, R_0, R_1).

## Contents

- `paper/specht_bounded_disk_v1.pdf`: the paper (v1, 14 pages).
- `paper/specht_bounded_disk_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
<!-- TIMESTAMP_PROOFS_END -->
