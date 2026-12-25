module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.Defs

import SpechtDisk.BochnerDisk
import SpechtDisk.ClassicalOrtho

@[expose] public section

/-!
# Paper Statements — Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials

Theorem numbers match version 1 of the paper (`specht_bounded_disk_v1.pdf`).
-/

noncomputable section

open Polynomial Finset

namespace SpechtDisk

/-- **Theorem 1.1 (Unified bounded-disk theorem for Bochner systems).**
For any Bochner polynomial system `(e, A, B₁, lam)` (meaning `deg (e ℓ) = ℓ`,
`A (e ℓ)'' + B₁ (e ℓ)' = -lam ℓ * e ℓ`, `A(x) > 0` on a nonempty open real interval, `0 ≤ lam 0`,
and uniform spectral gap `∃ c > 0, ∀ ℓ, c ≤ lam (ℓ + 1) - lam ℓ`), and any fixed `D ≥ 1`,
`B ≥ 0`, `s ≥ 0`, there exists `R > 0` such that every monic `p ∈ ℂ[X]` of degree `1 ≤ r ≤ D`
with all roots in `{|z| ≤ B}`, perturbed by `∑_{a=1}^t c_a e_{n_a}` (`t ≤ s`, `r < n_1 < ... < n_t`,
`c_a ∈ ℂ`), retains at least `r` zeros in `{|z| < R}` counted with multiplicity. -/
theorem thm_1_1_bochner_disk
    {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam)
    (D : ℕ) (hD : 1 ≤ D) (B : ℝ) (hB : 0 ≤ B) (s : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → 1 ≤ r → r ≤ D →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ s → StrictMono n → (∀ a : Fin t, r < n a) →
          r ≤ rootCountInBall
            (p + ∑ a : Fin t, Polynomial.C (c a) * (e (n a)).map (algebraMap ℝ ℂ)) 0 R :=
  thm_1_1_bochner_disk_proved hsys D hD B hB s

/-- **Corollary 1.2(i) (Physicists' Hermite polynomials).**
For any fixed `D ≥ 1`, `B ≥ 0`, `s ≥ 0`, the uniform bounded-disk conclusion of Theorem 1.1 holds
for the physicists' Hermite polynomials `physicistsHermite`. -/
theorem cor_1_2_hermite
    (D : ℕ) (hD : 1 ≤ D) (B : ℝ) (hB : 0 ≤ B) (s : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → 1 ≤ r → r ≤ D →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ s → StrictMono n → (∀ a : Fin t, r < n a) →
          r ≤ rootCountInBall
            (p + ∑ a : Fin t,
              Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ)) 0 R :=
  thm_1_1_bochner_disk_proved isBochnerSystem_physicistsHermite D hD B hB s

/-- **Corollary 1.2(i) (Hermite quadrinomial specialization).**
There exists a uniform radius `R > 0` such that every Hermite quadrinomial
`1 + 2 z + a H_n(z) + b H_m(z)` with `2 ≤ n`, `2 ≤ m` (including coincident `n = m` or vanishing
coefficients) has at least one zero in the disk `{|z| < R}` and hence in the horizontal strip
`{|Im z| < R}`. -/
theorem cor_1_2_hermite_quadrinomial :
    ∃ R : ℝ, 0 < R ∧
      ∀ (n m : ℕ) (a b : ℂ), 2 ≤ n → 2 ≤ m →
        ∃ z : ℂ, ‖z‖ < R ∧ |z.im| < R ∧
          (1 + 2 * Polynomial.X +
            Polynomial.C a * (physicistsHermite n).map (algebraMap ℝ ℂ) +
            Polynomial.C b * (physicistsHermite m).map (algebraMap ℝ ℂ)).eval z = 0 :=
  cor_1_2_hermite_quadrinomial_of_hermite (cor_1_2_hermite 1 le_rfl (1 / 2) (by norm_num) 2)

/-- **Corollary 1.2(ii) (Generalized Laguerre polynomials).**
For every real `α > -1` and fixed `D ≥ 1`, `B ≥ 0`, `s ≥ 0`, the uniform bounded-disk conclusion of
Theorem 1.1 holds for the generalized Laguerre polynomials `genLaguerre α`. -/
theorem cor_1_2_laguerre
    (α : ℝ) (hα : -1 < α)
    (D : ℕ) (hD : 1 ≤ D) (B : ℝ) (hB : 0 ≤ B) (s : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → 1 ≤ r → r ≤ D →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ s → StrictMono n → (∀ a : Fin t, r < n a) →
          r ≤ rootCountInBall
            (p + ∑ a : Fin t,
              Polynomial.C (c a) * (genLaguerre α (n a)).map (algebraMap ℝ ℂ)) 0 R :=
  thm_1_1_bochner_disk_proved (isBochnerSystem_genLaguerre α hα) D hD B hB s

/-- **Corollary 1.2(iii) (Jacobi polynomials).**
For every real `α > -1`, `β > -1` and fixed `D ≥ 1`, `B ≥ 0`, `s ≥ 0`, the uniform bounded-disk
conclusion of Theorem 1.1 holds for the Jacobi polynomials `jacobiPoly α β`. -/
theorem cor_1_2_jacobi
    (α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (D : ℕ) (hD : 1 ≤ D) (B : ℝ) (hB : 0 ≤ B) (s : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → 1 ≤ r → r ≤ D →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ s → StrictMono n → (∀ a : Fin t, r < n a) →
          r ≤ rootCountInBall
            (p + ∑ a : Fin t,
              Polynomial.C (c a) * (jacobiPoly α β (n a)).map (algebraMap ℝ ℂ)) 0 R :=
  thm_1_1_bochner_disk_proved (isBochnerSystem_jacobiPoly α β hα hβ) D hD B hB s

/-- **Theorem 1.4 (Real-center zero localization for sparse Hermite perturbations).**
For fixed `D ≥ 1`, `s ≥ 0`, `B ≥ 0`, real center `x ∈ ℝ`, and radii `0 < R₀ < R₁`, there exists
a threshold `N₀` (uniform over `1 ≤ j ≤ D`) such that for every `1 ≤ j ≤ D`, every monic
`p ∈ ℂ[X]` of degree `j ≤ r ≤ D` with all roots in `{|z| ≤ B}` and at least `j` roots (counted
with multiplicity) in `{|z - x| ≤ R₀}`, every `0 ≤ t ≤ s`, every strictly increasing sequence
`n : Fin t → ℕ` with `N₀ ≤ n a` and `r < n a`, and arbitrary `c : Fin t → ℂ`, the perturbed
polynomial `p + ∑ a, c a * H_{n a}` has at least `j` zeros in `{|z - x| < R₁}` counted with
multiplicity. -/
theorem thm_1_4_hermite_local
    (D : ℕ) (hD : 1 ≤ D) (s : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (x : ℝ) (R₀ R₁ : ℝ) (hR₀ : 0 < R₀) (hR : R₀ < R₁) :
    ∃ N₀ : ℕ,
      ∀ (j : ℕ), 1 ≤ j → j ≤ D →
        ∀ (p : Polynomial ℂ) (r : ℕ),
          p.Monic → p.natDegree = r → j ≤ r → r ≤ D →
          (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
          j ≤ rootCountInClosedBall p (x : ℂ) R₀ →
          ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
            t ≤ s → StrictMono n →
            (∀ a : Fin t, N₀ ≤ n a) → (∀ a : Fin t, r < n a) →
            j ≤ rootCountInBall
              (p + ∑ a : Fin t,
                Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ))
              (x : ℂ) R₁ :=
  thm_1_4_hermite_local_proved D hD s B hB x R₀ R₁ hR₀ hR

/-- **Corollary 1.5 (Localization around real zeros).**
For fixed `D ≥ 1`, `B ≥ 0`, `s ≥ 0`, real point `x₀ ∈ ℝ`, `1 ≤ m₀ ≤ D`, and `ε > 0`, there exists
`N₀` such that every monic `p ∈ ℂ[X]` of degree `m₀ ≤ r ≤ D` with all roots in `{|z| ≤ B}` having
a zero of multiplicity at least `m₀` at `x₀` retains at least `m₀` zeros (counted with multiplicity)
in `{|z - x₀| < ε}` after adding any `∑ a, c a * H_{n a}` with `t ≤ s`, `n` strictly increasing,
`N₀ ≤ n a`, and `r < n a`. -/
theorem cor_1_5_real_zero
    (D : ℕ) (hD : 1 ≤ D) (B : ℝ) (hB : 0 ≤ B) (s : ℕ)
    (x₀ : ℝ) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hmD : m₀ ≤ D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ,
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → m₀ ≤ r → r ≤ D →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        m₀ ≤ p.rootMultiplicity (x₀ : ℂ) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ s → StrictMono n →
          (∀ a : Fin t, N₀ ≤ n a) → (∀ a : Fin t, r < n a) →
          m₀ ≤ rootCountInBall
            (p + ∑ a : Fin t,
              Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ))
            (x₀ : ℂ) ε :=
  cor_1_5_real_zero_proved D hD B hB s x₀ m₀ hm₀ hmD ε hε

end SpechtDisk
