# What to read

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

This folder formalizes and proves in Lean 4.37.1 all main theorems and corollaries of *Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials* by Dave Goel (version 1; `specht_bounded_disk_v1.tex` sha256 `a1f9b80b15ac351d0a8ee82c73d6cba4f1cb038abaa351c45688c08d1049edc2`, `specht_bounded_disk_v1.pdf` sha256 `8660927cfd027785c0879495f8be513e321c27e4b5a6e591d927f8703360a1f1`):

- **Theorem 1.1 (`SpechtDisk.thm_1_1_bochner_disk`):** unified `(r, s)` bounded-disk theorem for any real polynomial Bochner Sturm–Liouville system `(e, A, B₁, lam)`.
- **Corollary 1.2 (`SpechtDisk.cor_1_2_hermite`, `SpechtDisk.cor_1_2_hermite_quadrinomial`, `SpechtDisk.cor_1_2_laguerre`, `SpechtDisk.cor_1_2_jacobi`):** bounded-disk conclusion of Theorem 1.1 for physicists' Hermite polynomials, Hermite quadrinomials, generalized Laguerre polynomials (`α > -1`), and Jacobi polynomials (`α, β > -1`), proved internally in `ClassicalOrtho.lean` by verifying `IsBochnerSystem` for each family.
- **Theorem 1.4 (`SpechtDisk.thm_1_4_hermite_local`):** real-center zero localization for fixed radii `0 < R₀ < R₁` around any `x ∈ ℝ`, with threshold `N₀` uniform over `1 ≤ j ≤ D`, when adding at most `s` Hermite modes whose degrees are all at least `N₀` and greater than `r`.
- **Corollary 1.5 (`SpechtDisk.cor_1_5_real_zero`):** localization of at least `m₀` zeros in `{|z - x₀| < ε}` around a real zero `x₀` of multiplicity at least `m₀` when adding at most `s` Hermite modes whose degrees are all at least `N₀` and greater than `r`.

Every declaration is proved unconditionally using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`. See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim mapping.

## What is not formalized

- Historical overview remarks and Table 1 (Section 1).
- Remark 1.3 (role of the sign condition `A(x) > 0` and Bessel polynomials).
- Remark 1.6 (counterexample showing necessity of a real center `x ∈ ℝ` in Theorem 1.4).
- Remark 3.4 (alternative sketch of the global Hermite disk theorem via Lemma 3.3).
- Section 4 (open problems on effective radii and non-classical orthogonal polynomials).

## Module layout (`SpechtDisk/`)

- [SpechtDisk/Defs.lean](SpechtDisk/Defs.lean): all public definitions used in the compared statements (`rootCountInBall`, `rootCountInClosedBall`, `IsBochnerSystem`, `physicistsHermite`, `genLaguerre`, `jacobiPoly`).
- [SpechtDisk/ClassicalOrtho.lean](SpechtDisk/ClassicalOrtho.lean): verifies `IsBochnerSystem` for `physicistsHermite`, `genLaguerre α` (`α > -1`), and `jacobiPoly α β` (`α, β > -1`) directly from their definitions, and proves the Hermite quadrinomial specialization `cor_1_2_hermite_quadrinomial_of_hermite`.
- [SpechtDisk/AnalyticCore.lean](SpechtDisk/AnalyticCore.lean): Rouché's theorem for complex polynomials on circles (`polynomial_rouche`, via `polynomial_argument_principle`), Cauchy derivative estimates on disks, the Harnack disk inequality (`harnack_disk`), and analytic logarithm of nonvanishing holomorphic functions on disks (`exists_analyticOnNhd_re_eq_log_norm_of_ball`).
- [SpechtDisk/AnalyticCompactness.lean](SpechtDisk/AnalyticCompactness.lean): circle avoidance for finite sets (`exists_circle_disjoint_finset`), conjugation symmetry of `Re h` forcing real derivative on the real axis (`im_deriv_eq_zero_of_re_conj_symm`), Schwarz reflection on real-centered disks (`re_eq_zero_of_re_conj_symm_of_real_zero`), Harnack–Montel compactness for families of analytic functions whose real parts are uniformly bounded above (`holomorphic_log_compactness`), and polynomial zero extraction inside a ball (`poly_factor_zeros_in_ball`).
- [SpechtDisk/HermiteOsc.lean](SpechtDisk/HermiteOsc.lean): normalized Hermite polynomials `phi_ℓ`, the harmonic oscillator ODE `y_ℓ'' + (k_ℓ² - z²) y_ℓ = 0`, and Volterra–Grönwall asymptotic bounds (Lemma 3.1).
- [SpechtDisk/BochnerODE.lean](SpechtDisk/BochnerODE.lean): algebra of the Bochner differential operator `T = A d²/dz² + B₁ d/dz`, exact spectral projectors `P_{m,j}` and group filters `S_m`, and polynomial expansions of iterated `T` and annihilating operators `L_m`.
- [SpechtDisk/BochnerODEBounds.lean](SpechtDisk/BochnerODEBounds.lean): uniform Cauchy bounds for spectral projectors, companion-matrix ODE propagation along paths avoiding the zeros of `A` via Grönwall's inequality, jet normalization, and the exponential upper bound and local lower bound needed for Step 1 of Lemma 2.1.
- [SpechtDisk/BochnerDisk.lean](SpechtDisk/BochnerDisk.lean): Steps 2–5 of Lemma 2.1 (group-filter persistence via Harnack compactness, conjugation symmetry, limiting principal symbol vanishing, and Rouché contradiction) and Section 2.2 (surviving bounded block and proof of Theorem 1.1).
- [SpechtDisk/HermiteLocal.lean](SpechtDisk/HermiteLocal.lean): local spectral isolation bound for finite Hermite sums (Lemma 3.2), single-mode deletion on shrinking concentric disks (Lemma 3.3), and Section 3.2 (proofs of Theorem 1.4 and Corollary 1.5).
- [SpechtDisk/Paper/Statements.lean](SpechtDisk/Paper/Statements.lean): all seven headline theorems wired cleanly to the library proofs.

## Where Lean takes another route

- **Classical orthogonal polynomial ODEs (Corollary 1.2):** rather than citing external tables (such as DLMF Table 18.8.1 or Szegő), `ClassicalOrtho.lean` proves exact degree and the Bochner differential equation directly by algebraic induction and binomial identities from the concrete recurrence / explicit sums in `Defs.lean`.
- **Harmonic compactness via analytic logarithms (`AnalyticCore.lean`, `AnalyticCompactness.lean`):** instead of invoking an external real-harmonic Harnack–Arzelà–Ascoli package, the Lean proof constructs a holomorphic logarithm `h_m` on each disk `G` with `Re h_m = K_m⁻¹ log |f_m / Z_m|` and `Im h_m(x₀) = 0`, bounds `|h_m|` on compact subdisks via the Borel–Carathéodory inequality, and extracts a locally uniformly convergent holomorphic subsequence via Montel's theorem (normal families) and diagonalization. This yields both the harmonic limit `u = Re h` and local uniform convergence of `h_m' = f_m' / (K_m f_m) → h' = 2 ∂_z u` directly.
- **ODE propagation across zeros of `A` (`BochnerODEBounds.lean`):** avoids contour integration by connecting `x₀` to any avoiding circle along explicit polygonal segments in `ℂ \ Z_A` and applying discrete/real Grönwall estimates along each segment, then extending across interior zeros of `A` via the maximum modulus principle.

## Comparing the statements and independent checkers

`RegistryChallenge.lean` reproduces all definitions from `SpechtDisk/Defs.lean` and states all seven compared theorems with open proofs (`sorry`), importing Mathlib only. `RegistrySolution.lean` re-exports `SpechtDisk`. `comparator.json` configures `lake comparator` to verify that `RegistrySolution` proves every theorem listed in `RegistryChallenge` with identical types and only Lean's three standard axioms.

- **Lean 4 kernel:** builds `SpechtDisk` and `RegistrySolution` from scratch with `lake build`.
- **Comparator (`lake comparator` and `--paranoid`):** compares `RegistryChallenge` and `RegistrySolution` in an isolated sandbox and replays the export through additional paranoid checks (including Lean's `leanchecker-paranoid` and bundled kernels).
- **NanoDa (`nanoda 0.4.32`):** an independent external kernel checker verifying the exported declarations using only Lean's three standard axioms. To invoke a standalone `nanoda 0.4.32` binary via `lake comparator` on Lean 4.37.1, copy `comparator.json` and add `"external_kernels": {"nanoda0432": ["/path/to/nanoda_bin"]}` (note that Lean 4.37.1 does not use the `enable_nanoda` key and reserves the key name `nanoda` for the bundled checker).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
