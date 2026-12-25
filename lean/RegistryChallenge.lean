-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Binomial

/-!
# Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials

The compared statements of the paper *Specht's (1965) Zero-Location Problem Solved for Hermite and
Laguerre Polynomials* by Dave Goel (theorem numbers as in version 1): Theorems 1.1 and 1.4 and
Corollaries 1.2 (all three classical families plus the Hermite quadrinomial specialization) and 1.5.
This file imports Mathlib only.

* First come the definitions (`rootCountInBall`, `rootCountInClosedBall`, `IsBochnerSystem`,
  `physicistsHermite`, `genLaguerre`, `jacobiPoly`).
* Then come the seven compared theorems with open proofs. The library `SpechtDisk` proves all
  seven using only Lean's three standard axioms, with no external results assumed.

Note on default values: for the zero polynomial `p = 0`, Mathlib sets `p.roots = 0` so
`rootCountInBall 0 c R = 0` and `rootCountInClosedBall 0 c R = 0`. In every theorem below using
`rootCountInBall` or `rootCountInClosedBall`, `p` is monic of degree `r ≥ 1`, every added basis
polynomial `e_{n_a}` has exact degree `n_a > r` (with strictly increasing `n_a`), so the perturbed
polynomial `F = p + ∑ a, c a * e_{n_a}` is always nonzero of degree at least `r` (its leading term
of degree `r` or higher cannot cancel). In `cor_1_2_hermite_quadrinomial`, `1 + 2 * X + C a * H_n +
C b * H_m` with `2 ≤ n, 2 ≤ m` is likewise always nonzero of degree at least `1`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace SpechtDisk

/-! ## Definitions -/

/-- Number of complex roots of `p` (counted with multiplicity) lying in the open disk
`{z : ℂ | ‖z - c‖ < R}`. For `p = 0`, `p.roots = 0`, so the count is `0`. -/
def rootCountInBall (p : Polynomial ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  open Classical in (p.roots.filter (fun z : ℂ => ‖z - c‖ < R)).card

/-- Number of complex roots of `p` (counted with multiplicity) lying in the closed disk
`{z : ℂ | ‖z - c‖ ≤ R}`. For `p = 0`, `p.roots = 0`, so the count is `0`. -/
def rootCountInClosedBall (p : Polynomial ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  open Classical in (p.roots.filter (fun z : ℂ => ‖z - c‖ ≤ R)).card

/-- A real polynomial sequence `e : ℕ → Polynomial ℝ` is a Bochner system with operator
`T = A(z) d²/dz² + B₁(z) d/dz` and eigenvalues `lam : ℕ → ℝ` when:
1. `deg (e ℓ) = ℓ` for every `ℓ ≥ 0` (in particular `e ℓ ≠ 0`),
2. `A * (e ℓ)'' + B₁ * (e ℓ)' = -lam ℓ * e ℓ` for every `ℓ ≥ 0`,
3. `A(x) > 0` on some nonempty open real interval `(a, b)`,
4. `0 ≤ lam 0` and the eigenvalues have a uniform positive spectral gap
   `∃ c > 0, ∀ ℓ, c ≤ lam (ℓ + 1) - lam ℓ`. -/
structure IsBochnerSystem (e : ℕ → Polynomial ℝ) (A B₁ : Polynomial ℝ) (lam : ℕ → ℝ) : Prop where
  degree_eq : ∀ ℓ : ℕ, (e ℓ).degree = (ℓ : WithBot ℕ)
  eigen_eq : ∀ ℓ : ℕ,
    A * (e ℓ).derivative.derivative + B₁ * (e ℓ).derivative = -(Polynomial.C (lam ℓ) * e ℓ)
  pos_interval : ∃ a b : ℝ, a < b ∧ ∀ x : ℝ, a < x → x < b → 0 < A.eval x
  lam_zero_nonneg : 0 ≤ lam 0
  spectral_gap : ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, c ≤ lam (ℓ + 1) - lam ℓ

/-- Physicists' Hermite polynomials `H_ℓ ∈ ℝ[X]` defined by the standard three-term recurrence
`H_0 = 1`, `H_1 = 2 X`, `H_{ℓ+2} = 2 X H_{ℓ+1} - 2(ℓ+1) H_ℓ`. -/
def physicistsHermite : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | n + 2 =>
      2 * Polynomial.X * physicistsHermite (n + 1) -
        Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n

/-- Generalized Laguerre polynomials `L_n^{(α)} ∈ ℝ[X]` defined by the explicit formula
`L_n^{(α)}(X) = ∑_{k=0}^n ((-1)^k / k!) * choose(n + α, n - k) * X^k`. -/
def genLaguerre (α : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * Ring.choose ((n : ℝ) + α) (n - k)) *
      Polynomial.X ^ k

/-- Classical Jacobi polynomials `P_n^{(α,β)} ∈ ℝ[X]` defined by the standard explicit formula
`P_n^{(α,β)}(X) = ∑_{k=0}^n choose(n + α, n - k) * choose(n + β, k) * ((X - 1)/2)^k * ((X + 1)/2)^{n-k}`. -/
def jacobiPoly (α β : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) *
      (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k *
      (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k)

/-! ## Compared Theorems -/

/-- **Theorem 1.1 (Unified bounded-disk theorem for Bochner systems).**
For any Bochner polynomial system `(e, A, B₁, lam)` satisfying `IsBochnerSystem e A B₁ lam`
(`deg (e ℓ) = ℓ`, `A * (e ℓ)'' + B₁ * (e ℓ)' = -lam ℓ * e ℓ`, `A(x) > 0` on a nonempty open real
interval `(a, b)`, `0 ≤ lam 0`, and uniform spectral gap `∃ c > 0, ∀ ℓ, c ≤ lam (ℓ + 1) - lam ℓ`),
and any fixed `D : ℕ` with `1 ≤ D`, `B : ℝ` with `0 ≤ B`, and `s : ℕ`, there exists `R > 0` such
that for every monic `p : Polynomial ℂ` of degree `r` with `1 ≤ r ≤ D` whose roots all satisfy
`‖z‖ ≤ B`, every `t ≤ s`, every strictly increasing `n : Fin t → ℕ` with `∀ a, r < n a`, and
arbitrary `c : Fin t → ℂ`, the perturbed polynomial `p + ∑ a, C (c a) * (e (n a)).map (algebraMap ℝ ℂ)`
has at least `r` complex zeros (counted with multiplicity) in `{z : ℂ | ‖z‖ < R}`. -/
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
            (p + ∑ a : Fin t, Polynomial.C (c a) * (e (n a)).map (algebraMap ℝ ℂ)) 0 R := by
  sorry

/-- **Corollary 1.2(i) (Physicists' Hermite polynomials).**
For any fixed `D : ℕ` with `1 ≤ D`, `B : ℝ` with `0 ≤ B`, and `s : ℕ`, there exists `R > 0` such
that for every monic `p : Polynomial ℂ` of degree `r` with `1 ≤ r ≤ D` whose roots all satisfy
`‖z‖ ≤ B`, every `t ≤ s`, every strictly increasing `n : Fin t → ℕ` with `∀ a, r < n a`, and
arbitrary `c : Fin t → ℂ`, the perturbed polynomial
`p + ∑ a, C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ)` has at least `r` complex zeros
(counted with multiplicity) in `{z : ℂ | ‖z‖ < R}`. -/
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
              Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ)) 0 R := by
  sorry

/-- **Corollary 1.2(i) (Hermite quadrinomial specialization).**
There exists a uniform radius `R > 0` such that for all `n m : ℕ` with `2 ≤ n` and `2 ≤ m`
(including coincident `n = m` or vanishing coefficients) and all `a b : ℂ`, the Hermite
quadrinomial `1 + 2 * X + C a * H_n + C b * H_m` has at least one complex zero `z` satisfying
`‖z‖ < R` and `|z.im| < R`. -/
theorem cor_1_2_hermite_quadrinomial :
    ∃ R : ℝ, 0 < R ∧
      ∀ (n m : ℕ) (a b : ℂ), 2 ≤ n → 2 ≤ m →
        ∃ z : ℂ, ‖z‖ < R ∧ |z.im| < R ∧
          (1 + 2 * Polynomial.X +
            Polynomial.C a * (physicistsHermite n).map (algebraMap ℝ ℂ) +
            Polynomial.C b * (physicistsHermite m).map (algebraMap ℝ ℂ)).eval z = 0 := by
  sorry

/-- **Corollary 1.2(ii) (Generalized Laguerre polynomials).**
For every real `α > -1`, `D : ℕ` with `1 ≤ D`, `B : ℝ` with `0 ≤ B`, and `s : ℕ`, there exists
`R > 0` such that for every monic `p : Polynomial ℂ` of degree `r` with `1 ≤ r ≤ D` whose roots all
satisfy `‖z‖ ≤ B`, every `t ≤ s`, every strictly increasing `n : Fin t → ℕ` with `∀ a, r < n a`,
and arbitrary `c : Fin t → ℂ`, the perturbed polynomial
`p + ∑ a, C (c a) * (genLaguerre α (n a)).map (algebraMap ℝ ℂ)` has at least `r` complex zeros
(counted with multiplicity) in `{z : ℂ | ‖z‖ < R}`. -/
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
              Polynomial.C (c a) * (genLaguerre α (n a)).map (algebraMap ℝ ℂ)) 0 R := by
  sorry

/-- **Corollary 1.2(iii) (Jacobi polynomials).**
For every real `α > -1`, `β > -1`, `D : ℕ` with `1 ≤ D`, `B : ℝ` with `0 ≤ B`, and `s : ℕ`, there
exists `R > 0` such that for every monic `p : Polynomial ℂ` of degree `r` with `1 ≤ r ≤ D` whose
roots all satisfy `‖z‖ ≤ B`, every `t ≤ s`, every strictly increasing `n : Fin t → ℕ` with
`∀ a, r < n a`, and arbitrary `c : Fin t → ℂ`, the perturbed polynomial
`p + ∑ a, C (c a) * (jacobiPoly α β (n a)).map (algebraMap ℝ ℂ)` has at least `r` complex zeros
(counted with multiplicity) in `{z : ℂ | ‖z‖ < R}`. -/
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
              Polynomial.C (c a) * (jacobiPoly α β (n a)).map (algebraMap ℝ ℂ)) 0 R := by
  sorry

/-- **Theorem 1.4 (Real-center zero localization for sparse Hermite perturbations).**
For fixed `D : ℕ` with `1 ≤ D`, `s : ℕ`, `B : ℝ` with `0 ≤ B`, real center `x : ℝ`, and radii
`0 < R₀ < R₁`, there exists a threshold `N₀ : ℕ` (uniform over `1 ≤ j ≤ D`) such that for every
`j : ℕ` with `1 ≤ j ≤ D`, every monic `p : Polynomial ℂ` of degree `r` with `j ≤ r ≤ D` whose
roots all satisfy `‖z‖ ≤ B` and at least `j` of whose roots (counted with multiplicity) lie in
`{z : ℂ | ‖z - (x : ℂ)‖ ≤ R₀}`, every `t ≤ s`, every strictly increasing `n : Fin t → ℕ` with
`∀ a, N₀ ≤ n a` and `∀ a, r < n a`, and arbitrary `c : Fin t → ℂ`, the perturbed polynomial
`p + ∑ a, C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ)` has at least `j` complex zeros
(counted with multiplicity) in `{z : ℂ | ‖z - (x : ℂ)‖ < R₁}`. -/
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
              (x : ℂ) R₁ := by
  sorry

/-- **Corollary 1.5 (Localization around real zeros).**
For fixed `D : ℕ` with `1 ≤ D`, `B : ℝ` with `0 ≤ B`, `s : ℕ`, real point `x₀ : ℝ`, `m₀ : ℕ` with
`1 ≤ m₀ ≤ D`, and `ε : ℝ` with `0 < ε`, there exists `N₀ : ℕ` such that for every monic
`p : Polynomial ℂ` of degree `r` with `m₀ ≤ r ≤ D` whose roots all satisfy `‖z‖ ≤ B` and which has
a zero of multiplicity at least `m₀` at `(x₀ : ℂ)`, every `t ≤ s`, every strictly increasing
`n : Fin t → ℕ` with `∀ a, N₀ ≤ n a` and `∀ a, r < n a`, and arbitrary `c : Fin t → ℂ`, the
perturbed polynomial `p + ∑ a, C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ)` has at
least `m₀` complex zeros (counted with multiplicity) in `{z : ℂ | ‖z - (x₀ : ℂ)‖ < ε}`. -/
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
            (x₀ : ℂ) ε := by
  sorry

end SpechtDisk
