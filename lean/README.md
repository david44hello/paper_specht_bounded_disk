<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs build under Lean 4.37.1 with zero custom axioms and zero `sorry` | passed |
| nanoda | an independent proof checker (`nanoda 0.4.32`), run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_specht_bounded_disk/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.
Lean 4 source: https://github.com/david44hello/paper_specht_bounded_disk/tree/main/lean

# Lean 4 Formalization: Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_specht_bounded_disk).

## Exact Scope

All main theorems and corollaries of version 1 of the paper are proved unconditionally using only Lean's three standard axioms, with no external results assumed:

1. **Theorem 1.1 (`SpechtDisk.thm_1_1_bochner_disk`):** Unified `(r, s)` bounded-disk theorem for any real polynomial Bochner system `(e, A, B₁, lam)` satisfying `IsBochnerSystem` (`deg e_ℓ = ℓ`, `A e_ℓ'' + B₁ e_ℓ' = -lam_ℓ e_ℓ`, `A(x) > 0` on a nonempty open real interval, `0 ≤ lam 0`, and uniform positive spectral gap).
2. **Corollary 1.2 (`SpechtDisk.cor_1_2_hermite`, `SpechtDisk.cor_1_2_hermite_quadrinomial`, `SpechtDisk.cor_1_2_laguerre`, `SpechtDisk.cor_1_2_jacobi`):** Bounded-disk conclusion of Theorem 1.1 for physicists' Hermite polynomials `physicistsHermite` (including the Hermite quadrinomial specialization `1 + 2z + a H_n(z) + b H_m(z)` for all `n, m ≥ 2`), generalized Laguerre polynomials `genLaguerre α` (`α > -1`), and Jacobi polynomials `jacobiPoly α β` (`α, β > -1`), proved internally in the library by verifying `IsBochnerSystem` for each family.
3. **Theorem 1.4 (`SpechtDisk.thm_1_4_hermite_local`):** For fixed `D ≥ 1`, `s ≥ 0`, `B ≥ 0`, a real center `x ∈ ℝ`, and fixed radii `0 < R₀ < R₁`, there exists a threshold `N₀` (uniform over `1 ≤ j ≤ D`) such that every monic `p` of degree `j ≤ r ≤ D` with all roots in `{|z| ≤ B}` and at least `j` roots in `{|z - x| ≤ R₀}`, after adding at most `s` Hermite terms `H_{n_a}` whose degrees are all at least `N₀` and greater than `r`, has at least `j` zeros (counted with multiplicity) in `{|z - x| < R₁}`.
4. **Corollary 1.5 (`SpechtDisk.cor_1_5_real_zero`):** For fixed `D ≥ 1`, `B ≥ 0`, `s ≥ 0`, a real point `x₀ ∈ ℝ`, `1 ≤ m₀ ≤ D`, and `ε > 0`, there exists `N₀` such that every monic `p` of degree `m₀ ≤ r ≤ D` with all roots in `{|z| ≤ B}` and a zero of multiplicity at least `m₀` at `x₀` retains at least `m₀` zeros (counted with multiplicity) in `{|z - x₀| < ε}` after adding at most `s` Hermite terms `H_{n_a}` whose degrees are all at least `N₀` and greater than `r`.

Not formalized: historical summary remarks and Table 1, Remarks 1.3, 1.6, and 3.4, and the open problems of Section 4.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim map and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture and definition details. `RegistryChallenge.lean` states all seven compared theorems together with all definitions, importing Mathlib only, for independent verification with `lake comparator`.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the frozen statement hashes (`FROZEN_STATEMENTS_SHA256SUMS`), scans every Lean source for forbidden constructs (allowing exactly the seven open theorem bodies in `RegistryChallenge.lean`), builds `SpechtDisk` and `RegistrySolution`, and confirms that every mapped declaration depends only on Lean's three standard axioms. It ends with:

       Audited 7 distinct declarations across 7 mapped rows (0 unmapped).
       PASS All mapped declarations use only permitted kernel axioms.
       PASS Build, source scan and mapped declaration audit.

3. To print Lean's axiom reports directly for the seven compared theorems, run `lake env lean PrintAxioms.lean`. To compare `RegistryChallenge.lean` against `RegistrySolution.lean` with `lake comparator`, run:

       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
