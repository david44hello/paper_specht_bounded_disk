module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.AnalyticCompactness

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Bochner Differential Operators, Spectral Projectors, ODE Grönwall Bounds, and Ratio Powers

Core differential-operator engine for Lemma 2.1 (`lem:group-filter`) and Lemma 3.2
(`lem:hermite-proj`):
1. `bochnerOpC`, `applyPolyOp`, and their exact eigenaction on Bochner polynomials;
2. `spectral_projector_cauchy_bound`: unified Cauchy bound on spectral projectors (serves both
   Lemma 2.1 Step 3 and Lemma 3.2);
3. `annihilator_symbol_split`: exact expansion of `L_m = ∏ (K_m⁻² T + γ_j I)` into its leading
   elementary-symmetric symbol plus `O(K_m⁻¹)` remainder uniformly bounded on compact sets;
4. `iter_bochnerOpC_no_const`: `(T)^k` has no zeroth-order term for `k ≥ 1`;
5. `jet_ne_zero_of_ode`, `exp_upper_of_annihilator`, `cauchy_lower_of_jet_norm`:
   ODE jet nonvanishing, ray-plus-circle Grönwall exponential upper bound across zeros of `A`,
   and Cauchy derivative lower bound;
6. `ratio_powers_tendsto`: induction `f_m^{(l)} / (K_m^l f_m) → H^l` locally uniformly.
-/

noncomputable section

open Polynomial Metric Filter Complex Finset
open scoped Topology

namespace SpechtDisk

/-! ### 1. Bochner operator and factored operator products -/

/-- Complexified second-order Bochner differential operator `T p = A p'' + B₁ p'`. -/
def bochnerOpC (A B₁ : Polynomial ℝ) (p : Polynomial ℂ) : Polynomial ℂ :=
  A.map (algebraMap ℝ ℂ) * p.derivative.derivative +
    B₁.map (algebraMap ℝ ℂ) * p.derivative

lemma bochnerOpC_add (A B₁ : Polynomial ℝ) (p q : Polynomial ℂ) :
    bochnerOpC A B₁ (p + q) = bochnerOpC A B₁ p + bochnerOpC A B₁ q := by
  unfold bochnerOpC
  simp only [derivative_add]
  ring

lemma bochnerOpC_C_mul (A B₁ : Polynomial ℝ) (a : ℂ) (p : Polynomial ℂ) :
    bochnerOpC A B₁ (Polynomial.C a * p) = Polynomial.C a * bochnerOpC A B₁ p := by
  unfold bochnerOpC
  simp only [derivative_C_mul]
  ring

lemma bochnerOpC_zero (A B₁ : Polynomial ℝ) : bochnerOpC A B₁ 0 = 0 := by
  simp [bochnerOpC]

lemma bochnerOpC_sum {ι : Type*} (A B₁ : Polynomial ℝ) (s : Finset ι) (f : ι → Polynomial ℂ) :
    bochnerOpC A B₁ (∑ i ∈ s, f i) = ∑ i ∈ s, bochnerOpC A B₁ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bochnerOpC_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bochnerOpC_add, ih]

lemma bochnerOpC_eigen {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) :
    bochnerOpC A B₁ ((e ℓ).map (algebraMap ℝ ℂ)) =
      -(Polynomial.C (lam ℓ : ℂ) * (e ℓ).map (algebraMap ℝ ℂ)) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (hsys.eigen_eq ℓ)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C] at h
  unfold bochnerOpC
  rw [Polynomial.derivative_map, Polynomial.derivative_map]
  exact h

/-- Apply a list of affine factors `∏_{(α,β)} (α I + β T)` recursively to `p`. -/
def applyPolyOp (A B₁ : Polynomial ℝ) : List (ℂ × ℂ) → Polynomial ℂ → Polynomial ℂ
  | [], p => p
  | (α, β) :: fs, p =>
      let q := applyPolyOp A B₁ fs p
      Polynomial.C α * q + Polynomial.C β * bochnerOpC A B₁ q

lemma applyPolyOp_add (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ)) (p q : Polynomial ℂ) :
    applyPolyOp A B₁ fs (p + q) = applyPolyOp A B₁ fs p + applyPolyOp A B₁ fs q := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨α, β⟩
    simp only [applyPolyOp, ih, bochnerOpC_add]
    ring

lemma applyPolyOp_C_mul (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ)) (a : ℂ) (p : Polynomial ℂ) :
    applyPolyOp A B₁ fs (Polynomial.C a * p) = Polynomial.C a * applyPolyOp A B₁ fs p := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨α, β⟩
    simp only [applyPolyOp, ih, bochnerOpC_C_mul]
    ring

lemma applyPolyOp_zero (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ)) :
    applyPolyOp A B₁ fs 0 = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨α, β⟩
    simp [applyPolyOp, ih, bochnerOpC_zero]

lemma applyPolyOp_sum {ι : Type*} (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ))
    (s : Finset ι) (f : ι → Polynomial ℂ) :
    applyPolyOp A B₁ fs (∑ i ∈ s, f i) = ∑ i ∈ s, applyPolyOp A B₁ fs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyPolyOp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, applyPolyOp_add, ih]

lemma applyPolyOp_eigen (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ)) (p : Polynomial ℂ) (μ : ℂ)
    (heig : bochnerOpC A B₁ p = -(Polynomial.C μ * p)) :
    applyPolyOp A B₁ fs p =
      Polynomial.C (fs.map fun f => f.1 - f.2 * μ).prod * p := by
  induction fs with
  | nil => simp [applyPolyOp]
  | cons f fs ih =>
    rcases f with ⟨α, β⟩
    simp only [applyPolyOp, ih, bochnerOpC_C_mul, heig, List.map_cons, List.prod_cons,
      map_mul, map_sub]
    ring

/-! ### 2. Polynomial iterated derivatives vs complex analytic iterated derivatives -/

lemma iteratedDeriv_poly_eval (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => p.eval z) = fun z : ℂ => (Polynomial.derivative^[k] p).eval z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext z
    exact (Polynomial.hasDerivAt (Polynomial.derivative^[k] p) z).deriv

/-! ### 3. Differential operator expansion & Spectral projector Cauchy bound -/

/-- Apply `T` to a single term `P * p^{(k)}`, producing a 3-term linear combination of
`p^{(k)}`, `p^{(k+1)}`, `p^{(k+2)}`. -/
lemma bochnerOpC_mul_iterDeriv (A B₁ : Polynomial ℝ) (P p : Polynomial ℂ) (k : ℕ) :
    bochnerOpC A B₁ (P * Polynomial.derivative^[k] p) =
      bochnerOpC A B₁ P * Polynomial.derivative^[k] p +
      (2 * A.map (algebraMap ℝ ℂ) * P.derivative + B₁.map (algebraMap ℝ ℂ) * P) *
        Polynomial.derivative^[k + 1] p +
      (A.map (algebraMap ℝ ℂ) * P) * Polynomial.derivative^[k + 2] p := by
  unfold bochnerOpC
  have hd1 : (P * Polynomial.derivative^[k] p).derivative =
      P.derivative * Polynomial.derivative^[k] p + P * Polynomial.derivative^[k + 1] p := by
    rw [derivative_mul, Function.iterate_succ_apply']
  have hd2 : (P * Polynomial.derivative^[k] p).derivative.derivative =
      P.derivative.derivative * Polynomial.derivative^[k] p +
      2 * P.derivative * Polynomial.derivative^[k + 1] p +
      P * Polynomial.derivative^[k + 2] p := by
    have hsucc1 : (Polynomial.derivative^[k] p).derivative = Polynomial.derivative^[k + 1] p :=
      (Function.iterate_succ_apply' Polynomial.derivative k p).symm
    have hsucc2 : (Polynomial.derivative^[k + 1] p).derivative = Polynomial.derivative^[k + 2] p :=
      (Function.iterate_succ_apply' Polynomial.derivative (k + 1) p).symm
    rw [hd1, derivative_add, derivative_mul, derivative_mul, hsucc1, hsucc2]
    ring
  rw [hd2, hd1]
  ring

/-- Polynomial coefficient recursion for `applyPolyOp A B₁ fs`:
`applyPolyOp A B₁ fs p = ∑ k ∈ range (2 * fs.length + 1), diffOpCoeff A B₁ fs k * p^{(k)}`. -/
def diffOpCoeff (A B₁ : Polynomial ℝ) : List (ℂ × ℂ) → ℕ → Polynomial ℂ
  | [], k => if k = 0 then 1 else 0
  | (α, β) :: fs, k =>
      let prev := diffOpCoeff A B₁ fs
      Polynomial.C α * prev k +
      Polynomial.C β * bochnerOpC A B₁ (prev k) +
      (if 1 ≤ k then
        Polynomial.C β * (2 * A.map (algebraMap ℝ ℂ) * (prev (k - 1)).derivative +
          B₁.map (algebraMap ℝ ℂ) * prev (k - 1))
      else 0) +
      (if 2 ≤ k then
        Polynomial.C β * (A.map (algebraMap ℝ ℂ) * prev (k - 2))
      else 0)

private lemma diffOpCoeff_cons (A B₁ : Polynomial ℝ) (α β : ℂ) (fs : List (ℂ × ℂ)) (k : ℕ) :
    diffOpCoeff A B₁ ((α, β) :: fs) k =
      Polynomial.C α * diffOpCoeff A B₁ fs k +
      Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k) +
      (if 1 ≤ k then
        Polynomial.C β * (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs (k - 1)).derivative +
          B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 1))
      else 0) +
      (if 2 ≤ k then
        Polynomial.C β * (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 2))
      else 0) := rfl

lemma diffOpCoeff_eq_zero_of_gt (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ)) {k : ℕ}
    (hk : 2 * fs.length < k) : diffOpCoeff A B₁ fs k = 0 := by
  induction fs generalizing k with
  | nil =>
    simp only [List.length_nil, mul_zero] at hk
    simp [diffOpCoeff, Nat.ne_of_gt hk]
  | cons f fs ih =>
    rcases f with ⟨α, β⟩
    simp only [List.length_cons] at hk
    rw [diffOpCoeff_cons]
    have h0 : diffOpCoeff A B₁ fs k = 0 := ih (by omega)
    have h1 : diffOpCoeff A B₁ fs (k - 1) = 0 := ih (by omega)
    have h2 : diffOpCoeff A B₁ fs (k - 2) = 0 := ih (by omega)
    rw [h0, h1, h2]
    simp [bochnerOpC_zero]

lemma applyPolyOp_eq_sum_diffOpCoeff (A B₁ : Polynomial ℝ) (fs : List (ℂ × ℂ)) (p : Polynomial ℂ) :
    applyPolyOp A B₁ fs p =
      ∑ k ∈ Finset.range (2 * fs.length + 1), diffOpCoeff A B₁ fs k * (Polynomial.derivative^[k] p) := by
  induction fs with
  | nil => simp [applyPolyOp, diffOpCoeff]
  | cons f fs ih =>
    rcases f with ⟨α, β⟩
    simp only [applyPolyOp, ih, List.length_cons, Finset.mul_sum, bochnerOpC_sum]
    rw [← Finset.sum_add_distrib]
    simp_rw [bochnerOpC_mul_iterDeriv]
    -- Split LHS into 4 sums shifted by 0, 0, 1, 2
    have hLHS :
        ∑ k ∈ Finset.range (2 * fs.length + 1),
          (Polynomial.C α * (diffOpCoeff A B₁ fs k * Polynomial.derivative^[k] p) +
           Polynomial.C β *
            (bochnerOpC A B₁ (diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k] p +
             (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs k).derivative +
               B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k + 1] p +
             (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k + 2] p)) =
        (∑ k ∈ Finset.range (2 * (fs.length + 1) + 1),
          (Polynomial.C α * diffOpCoeff A B₁ fs k +
           Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k)) * Polynomial.derivative^[k] p) +
        (∑ k ∈ Finset.range (2 * (fs.length + 1) + 1),
          (if 1 ≤ k then Polynomial.C β *
            (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs (k - 1)).derivative +
             B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 1)) else 0) * Polynomial.derivative^[k] p) +
        (∑ k ∈ Finset.range (2 * (fs.length + 1) + 1),
          (if 2 ≤ k then Polynomial.C β *
            (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 2)) else 0) * Polynomial.derivative^[k] p) := by
      -- Extend first sum by 2 zero terms, shift second by 1, third by 2
      have hsplit :
          ∑ k ∈ Finset.range (2 * fs.length + 1),
            (Polynomial.C α * (diffOpCoeff A B₁ fs k * Polynomial.derivative^[k] p) +
             Polynomial.C β *
              (bochnerOpC A B₁ (diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k] p +
               (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs k).derivative +
                 B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k + 1] p +
               (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k + 2] p)) =
          (∑ k ∈ Finset.range (2 * fs.length + 1),
            (Polynomial.C α * diffOpCoeff A B₁ fs k +
             Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k)) * Polynomial.derivative^[k] p) +
          (∑ k ∈ Finset.range (2 * fs.length + 1),
            Polynomial.C β * (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs k).derivative +
               B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs k) * Polynomial.derivative^[k + 1] p) +
          (∑ k ∈ Finset.range (2 * fs.length + 1),
            Polynomial.C β * (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs k) *
              Polynomial.derivative^[k + 2] p) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit]
      congr 1
      · congr 1
        · symm
          rw [show 2 * (fs.length + 1) + 1 = (2 * fs.length + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
          have h1 : diffOpCoeff A B₁ fs (2 * fs.length + 1) = 0 := diffOpCoeff_eq_zero_of_gt A B₁ fs (by omega)
          have h2 : diffOpCoeff A B₁ fs (2 * fs.length + 1 + 1) = 0 := diffOpCoeff_eq_zero_of_gt A B₁ fs (by omega)
          simp [h1, h2, bochnerOpC_zero]
        · symm
          rw [show 2 * (fs.length + 1) + 1 = (2 * fs.length + 1 + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ']
          have hlast : diffOpCoeff A B₁ fs (2 * fs.length + 1 + 1 - 1) = 0 :=
            diffOpCoeff_eq_zero_of_gt A B₁ fs (by omega)
          have hge1 : 1 ≤ 2 * fs.length + 1 + 1 := by omega
          simp only [hge1, show ¬ 1 ≤ 0 by omega, ↓reduceIte, hlast, derivative_zero, mul_zero,
            add_zero, zero_mul]
          refine Finset.sum_congr rfl fun k _ => by
            have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
            simp [hk1]
      · symm
        rw [show 2 * (fs.length + 1) + 1 = (2 * fs.length + 1 + 1) + 1 by omega,
          Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => by
          have h2 : 2 ≤ k + 1 + 1 := by omega
          have hsub : k + 1 + 1 - 2 = k := by omega
          simp [h2, hsub]
    rw [hLHS]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diffOpCoeff_cons]
    ring

/-- Leibniz rule for iterated polynomial derivatives. -/
lemma poly_deriv_leibniz (n : ℕ) (U V : Polynomial ℂ) :
    Polynomial.derivative^[n] (U * V) =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (Nat.choose n i : ℂ) *
          (Polynomial.derivative^[n - i] U * Polynomial.derivative^[i] V) := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Function.iterate_succ_apply', ihn, derivative_sum]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add]
    have hsplit :
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n i : ℂ) *
            ((Polynomial.derivative^[n - i] U).derivative * Polynomial.derivative^[i] V +
             Polynomial.derivative^[n - i] U * (Polynomial.derivative^[i] V).derivative) =
        (∑ i ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n i : ℂ) *
            (Polynomial.derivative^[n + 1 - i] U * Polynomial.derivative^[i] V)) +
        (∑ i ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n i : ℂ) *
            (Polynomial.derivative^[n - i] U * Polynomial.derivative^[i + 1] V)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : (Polynomial.derivative^[n - i] U).derivative =
          Polynomial.derivative^[n + 1 - i] U := by
        rw [show n + 1 - i = (n - i) + 1 by omega, Function.iterate_succ_apply']
      have h2 : (Polynomial.derivative^[i] V).derivative = Polynomial.derivative^[i + 1] V := by
        rw [Function.iterate_succ_apply']
      rw [h1, h2]; ring
    rw [hsplit]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Function.iterate_zero, id_eq, Nat.cast_one, map_one, one_mul]
    have hmid :
        (∑ i ∈ Finset.range n,
          Polynomial.C (Nat.choose n (i + 1) : ℂ) *
            (Polynomial.derivative^[n + 1 - (i + 1)] U * Polynomial.derivative^[i + 1] V)) +
        (∑ i ∈ Finset.range n,
          Polynomial.C (Nat.choose n i : ℂ) *
            (Polynomial.derivative^[n - i] U * Polynomial.derivative^[i + 1] V)) =
        ∑ i ∈ Finset.range n,
          Polynomial.C (Nat.choose (n + 1) (i + 1) : ℂ) *
            (Polynomial.derivative^[n + 1 - (i + 1)] U * Polynomial.derivative^[i + 1] V) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : n + 1 - (i + 1) = n - i := by omega
      have hpas : (Nat.choose (n + 1) (i + 1) : ℂ) =
          (Nat.choose n (i + 1) : ℂ) + (Nat.choose n i : ℂ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [hsub, hpas, map_add]; ring
    linear_combination hmid

lemma poly_deriv_C_mul (j : ℕ) (c : ℂ) (P : Polynomial ℂ) :
    Polynomial.derivative^[j] (Polynomial.C c * P) = Polynomial.C c * Polynomial.derivative^[j] P := by
  induction j with
  | zero => simp
  | succ t iht => simp [Function.iterate_succ_apply', iht]

lemma poly_deriv_add (j : ℕ) (P R : Polynomial ℂ) :
    Polynomial.derivative^[j] (P + R) = Polynomial.derivative^[j] P + Polynomial.derivative^[j] R := by
  induction j with
  | zero => simp
  | succ t iht => simp [Function.iterate_succ_apply', iht, derivative_add]

lemma poly_iter_deriv_bound {Q : Set ℂ} (hQ : IsCompact Q) (P : Polynomial ℂ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ j, ∀ z ∈ Q, ‖(Polynomial.derivative^[i] P).eval z‖ ≤ M := by
  have h1 : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Q, ‖(Polynomial.derivative^[i] P).eval z‖ ≤ M := by
    intro i
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact ⟨0, le_rfl, fun _ h => h.elim⟩
    · obtain ⟨z₀, _, hmax⟩ := hQ.exists_isMaxOn hQne (Polynomial.derivative^[i] P).continuous.norm.continuousOn
      exact ⟨‖(Polynomial.derivative^[i] P).eval z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
  choose M hM0 hM using h1
  refine ⟨∑ i ∈ Finset.range (j + 1), M i, Finset.sum_nonneg fun i _ => hM0 i,
    fun i hi z hz => (hM i z hz).trans (Finset.single_le_sum (fun t _ => hM0 t) (Finset.mem_range.mpr (by omega)))⟩

lemma poly_mul_deriv_bound {Q : Set ℂ} (hQ : IsCompact Q) (P : Polynomial ℂ) (j : ℕ) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ (R : Polynomial ℂ) (B : ℝ),
      (∀ i ≤ j, ∀ z ∈ Q, ‖(Polynomial.derivative^[i] R).eval z‖ ≤ B) →
      ∀ z ∈ Q, ‖(Polynomial.derivative^[j] (P * R)).eval z‖ ≤ C_P * B := by
  have hP_all : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Q, ‖(Polynomial.derivative^[i] P).eval z‖ ≤ M := by
    intro i
    obtain ⟨M, hM0, hM⟩ := poly_iter_deriv_bound hQ P i
    exact ⟨M, hM0, fun z hz => hM i le_rfl z hz⟩
  choose MP hMP0 hMP using hP_all
  refine ⟨∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℝ) * MP (j - i),
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hMP0 _),
    fun R B hR z hz => ?_⟩
  rw [poly_deriv_leibniz j P R]
  change ‖(Polynomial.evalRingHom z) (∑ i ∈ Finset.range (j + 1), _)‖ ≤ _
  rw [map_sum]
  calc ‖∑ i ∈ Finset.range (j + 1), _‖
      ≤ ∑ i ∈ Finset.range (j + 1),
          ‖(Polynomial.C (Nat.choose j i : ℂ) *
            (Polynomial.derivative^[j - i] P * Polynomial.derivative^[i] R)).eval z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℝ) * MP (j - i) * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [eval_mul, eval_C, norm_mul, Complex.norm_natCast]
        have h1 := hMP (j - i) z hz
        have h2 := hR i hij z hz
        calc (Nat.choose j i : ℝ) * (‖(Polynomial.derivative^[j - i] P).eval z‖ *
              ‖(Polynomial.derivative^[i] R).eval z‖)
            ≤ (Nat.choose j i : ℝ) * (MP (j - i) * B) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (hMP0 _)) (Nat.cast_nonneg _)
          _ = (Nat.choose j i : ℝ) * MP (j - i) * B := by ring
    _ = (∑ i ∈ Finset.range (j + 1), (Nat.choose j i : ℝ) * MP (j - i)) * B :=
        (Finset.sum_mul _ _ _).symm

/-- Polynomial-norm bound on `diffOpCoeff`: if `‖f.1‖ ≤ A_bd` and `‖f.2‖ ≤ B_bd` for every
`f ∈ fs`, then all derivatives of `diffOpCoeff A B₁ fs k` on a compact set `Q` are uniformly
bounded by `C(A, B₁, Q, fs.length, j) * (A_bd + B_bd) ^ fs.length`. -/
lemma diffOpCoeff_deriv_bound (A B₁ : Polynomial ℝ) {Q : Set ℂ} (hQ : IsCompact Q) :
    ∀ (m : ℕ) (j : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (fs : List (ℂ × ℂ)) (S : ℝ), 0 ≤ S → fs.length = m →
        (∀ f ∈ fs, ‖f.1‖ ≤ S ∧ ‖f.2‖ ≤ S) →
        ∀ k : ℕ, ∀ z ∈ Q, ‖(Polynomial.derivative^[j] (diffOpCoeff A B₁ fs k)).eval z‖ ≤ C * S ^ m := by
  intro m
  induction m with
  | zero =>
    intro j
    refine ⟨1, zero_le_one, fun fs S hS hlen _ k z _ => ?_⟩
    have hnil : fs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [pow_zero, mul_one]
    unfold diffOpCoeff
    split_ifs with hk
    · cases j with
      | zero => simp
      | succ j => simp [Function.iterate_succ_apply]
    · simp
  | succ m ih =>
    -- Now combine ih for j, j+1, j+2 using poly_mul_deriv_bound
    intro j
    choose C_ih hC_ih0 hC_ih using ih
    let B_max : ℝ := ∑ i ∈ Finset.range (j + 3), C_ih i
    have hB_max0 : 0 ≤ B_max := Finset.sum_nonneg fun i _ => hC_ih0 i
    have hB_le : ∀ i ≤ j + 2, C_ih i ≤ B_max := fun i hi =>
      Finset.single_le_sum (f := C_ih) (fun t _ => hC_ih0 t) (Finset.mem_range.mpr (by omega))
    obtain ⟨CA, hCA0, hCA⟩ := poly_mul_deriv_bound hQ (A.map (algebraMap ℝ ℂ)) j
    obtain ⟨C2A, hC2A0, hC2A⟩ := poly_mul_deriv_bound hQ (2 * A.map (algebraMap ℝ ℂ)) j
    obtain ⟨CB1, hCB10, hCB1⟩ := poly_mul_deriv_bound hQ (B₁.map (algebraMap ℝ ℂ)) j
    refine ⟨(1 + CA + CB1 + C2A + CB1 + CA) * B_max, by positivity,
      fun fs S hS hlen hfs k z hz => ?_⟩
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      rcases f with ⟨α, β⟩
      have hlen' : fs.length = m := by simpa using hlen
      have hα : ‖α‖ ≤ S := (hfs (α, β) List.mem_cons_self).1
      have hβ : ‖β‖ ≤ S := (hfs (α, β) List.mem_cons_self).2
      have hfs' : ∀ g ∈ fs, ‖g.1‖ ≤ S ∧ ‖g.2‖ ≤ S := fun g hg =>
        hfs g (List.mem_cons_of_mem _ hg)
      have hprev_bd : ∀ (r : ℕ) (i : ℕ), i ≤ j + 2 → ∀ w ∈ Q,
          ‖(Polynomial.derivative^[i] (diffOpCoeff A B₁ fs r)).eval w‖ ≤ B_max * S ^ m := fun r i hi w hw =>
        (hC_ih i fs S hS hlen' hfs' r w hw).trans
          (mul_le_mul_of_nonneg_right (hB_le i hi) (pow_nonneg hS m))
      have hiter_C : ∀ (c : ℂ) (P : Polynomial ℂ),
          Polynomial.derivative^[j] (Polynomial.C c * P) = Polynomial.C c * Polynomial.derivative^[j] P :=
        poly_deriv_C_mul j
      have hiter_add : ∀ (P R : Polynomial ℂ),
          Polynomial.derivative^[j] (P + R) = Polynomial.derivative^[j] P + Polynomial.derivative^[j] R :=
        poly_deriv_add j
      -- Bound each of the 4 terms in diffOpCoeff A B₁ ((α, β) :: fs) k
      have ht1 : ‖(Polynomial.derivative^[j] (Polynomial.C α * diffOpCoeff A B₁ fs k)).eval z‖ ≤
          1 * B_max * S ^ (m + 1) := by
        rw [hiter_C, eval_mul, eval_C, norm_mul, pow_succ']
        calc ‖α‖ * ‖(Polynomial.derivative^[j] (diffOpCoeff A B₁ fs k)).eval z‖
            ≤ S * (B_max * S ^ m) :=
              mul_le_mul hα (hprev_bd k j (by omega) z hz) (norm_nonneg _) hS
          _ = 1 * B_max * (S * S ^ m) := by ring
      have ht2 : ‖(Polynomial.derivative^[j] (Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k))).eval z‖ ≤
          (CA + CB1) * B_max * S ^ (m + 1) := by
        rw [hiter_C, eval_mul, eval_C, norm_mul, pow_succ']
        unfold bochnerOpC
        rw [hiter_add, eval_add]
        have hA2 := hCA (diffOpCoeff A B₁ fs k).derivative.derivative (B_max * S ^ m) (fun i hi w hw => by
          have : Polynomial.derivative^[i] (diffOpCoeff A B₁ fs k).derivative.derivative =
              Polynomial.derivative^[i + 2] (diffOpCoeff A B₁ fs k) := by
            rw [Function.iterate_add_apply]; rfl
          rw [this]; exact hprev_bd k (i + 2) (by omega) w hw) z hz
        have hB1' := hCB1 (diffOpCoeff A B₁ fs k).derivative (B_max * S ^ m) (fun i hi w hw => by
          have : Polynomial.derivative^[i] (diffOpCoeff A B₁ fs k).derivative =
              Polynomial.derivative^[i + 1] (diffOpCoeff A B₁ fs k) := by
            rw [Function.iterate_add_apply]; rfl
          rw [this]; exact hprev_bd k (i + 1) (by omega) w hw) z hz
        have hsum : ‖(Polynomial.derivative^[j] (A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs k).derivative.derivative)).eval z +
            (Polynomial.derivative^[j] (B₁.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs k).derivative)).eval z‖ ≤
            (CA + CB1) * (B_max * S ^ m) :=
          (norm_add_le _ _).trans (by linarith)
        calc ‖β‖ * _ ≤ S * ((CA + CB1) * (B_max * S ^ m)) :=
              mul_le_mul hβ hsum (norm_nonneg _) hS
          _ = (CA + CB1) * B_max * (S * S ^ m) := by ring
      have ht3 : ‖(Polynomial.derivative^[j]
          (if 1 ≤ k then Polynomial.C β *
            (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs (k - 1)).derivative +
             B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 1)) else 0)).eval z‖ ≤
          (C2A + CB1) * B_max * S ^ (m + 1) := by
        split_ifs with hk1
        · rw [hiter_C, eval_mul, eval_C, norm_mul, hiter_add, eval_add, pow_succ']
          have h1 := hC2A (diffOpCoeff A B₁ fs (k - 1)).derivative (B_max * S ^ m) (fun i hi w hw => by
            have : Polynomial.derivative^[i] (diffOpCoeff A B₁ fs (k - 1)).derivative =
                Polynomial.derivative^[i + 1] (diffOpCoeff A B₁ fs (k - 1)) := by
              rw [Function.iterate_add_apply]; rfl
            rw [this]; exact hprev_bd (k - 1) (i + 1) (by omega) w hw) z hz
          have h2 := hCB1 (diffOpCoeff A B₁ fs (k - 1)) (B_max * S ^ m)
            (fun i hi w hw => hprev_bd (k - 1) i (by omega) w hw) z hz
          have hsum := (norm_add_le _ _).trans (add_le_add h1 h2)
          calc ‖β‖ * _ ≤ S * ((C2A + CB1) * (B_max * S ^ m)) :=
                mul_le_mul hβ (by linarith) (norm_nonneg _) hS
            _ = (C2A + CB1) * B_max * (S * S ^ m) := by ring
        · simp only [Function.iterate_fixed (derivative_zero (R := ℂ)), eval_zero, norm_zero]
          positivity
      have ht4 : ‖(Polynomial.derivative^[j]
          (if 2 ≤ k then Polynomial.C β * (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 2)) else 0)).eval z‖ ≤
          CA * B_max * S ^ (m + 1) := by
        split_ifs with hk2
        · rw [hiter_C, eval_mul, eval_C, norm_mul, pow_succ']
          have h1 := hCA (diffOpCoeff A B₁ fs (k - 2)) (B_max * S ^ m)
            (fun i hi w hw => hprev_bd (k - 2) i (by omega) w hw) z hz
          calc ‖β‖ * _ ≤ S * (CA * (B_max * S ^ m)) :=
                mul_le_mul hβ h1 (norm_nonneg _) hS
            _ = CA * B_max * (S * S ^ m) := by ring
        · simp only [Function.iterate_fixed (derivative_zero (R := ℂ)), eval_zero, norm_zero]
          positivity
      rw [diffOpCoeff_cons]
      rw [hiter_add, hiter_add, hiter_add, eval_add, eval_add, eval_add]
      have h1234 := norm_add_le (E := ℂ)
        ((Polynomial.derivative^[j] (Polynomial.C α * diffOpCoeff A B₁ fs k)).eval z +
          (Polynomial.derivative^[j] (Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k))).eval z +
          (Polynomial.derivative^[j] (if 1 ≤ k then Polynomial.C β *
            (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs (k - 1)).derivative +
              B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 1)) else 0)).eval z)
        ((Polynomial.derivative^[j] (if 2 ≤ k then
          Polynomial.C β * (A.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 2)) else 0)).eval z)
      have h123 := norm_add_le (E := ℂ)
        ((Polynomial.derivative^[j] (Polynomial.C α * diffOpCoeff A B₁ fs k)).eval z +
          (Polynomial.derivative^[j] (Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k))).eval z)
        ((Polynomial.derivative^[j] (if 1 ≤ k then Polynomial.C β *
          (2 * A.map (algebraMap ℝ ℂ) * (diffOpCoeff A B₁ fs (k - 1)).derivative +
            B₁.map (algebraMap ℝ ℂ) * diffOpCoeff A B₁ fs (k - 1)) else 0)).eval z)
      have h12 := norm_add_le (E := ℂ)
        ((Polynomial.derivative^[j] (Polynomial.C α * diffOpCoeff A B₁ fs k)).eval z)
        ((Polynomial.derivative^[j] (Polynomial.C β * bochnerOpC A B₁ (diffOpCoeff A B₁ fs k))).eval z)
      linarith

/-- **Unified Spectral Projector Cauchy Bound (Lemma 2.1 Step 3 & Lemma 3.2).**
For any compact `Q ⊆ ℂ`, `ε > 0`, `M ≥ 1`, and spectral gap `c_gap > 0`, there exists `C > 0`
such that for any sum `f = ∑_{ℓ ∈ S} a_ℓ e_ℓ` of at most `M` Bochner eigenpolynomials with
eigenvalues in `[0, Λ]` separated by at least `c_gap`, for every `ℓ ∈ S`, `z ∈ Q`, and any bound
`B_f ≥ 0` with `‖f(w)‖ ≤ B_f` on `closedBall z ε`:
`‖a_ℓ e_ℓ(z)‖ ≤ C * (1 + Λ)^(M - 1) * B_f`. -/
theorem spectral_projector_cauchy_bound (A B₁ : Polynomial ℝ) {Q : Set ℂ} (hQ : IsCompact Q)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) {c_gap : ℝ} (hc : 0 < c_gap) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℕ) (e : ℕ → Polynomial ℝ) (lam : ℕ → ℝ) (a : ℕ → ℂ) (Λ : ℝ),
        S.card ≤ M → 0 ≤ Λ →
        (∀ ℓ ∈ S, bochnerOpC A B₁ ((e ℓ).map (algebraMap ℝ ℂ)) =
          -(Polynomial.C (lam ℓ : ℂ) * (e ℓ).map (algebraMap ℝ ℂ))) →
        (∀ ℓ ∈ S, 0 ≤ lam ℓ ∧ lam ℓ ≤ Λ) →
        (∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, ℓ₁ ≠ ℓ₂ → c_gap ≤ |lam ℓ₁ - lam ℓ₂|) →
        ∀ ℓ ∈ S, ∀ z ∈ Q, ∀ B_f : ℝ, 0 ≤ B_f →
          (∀ w ∈ closedBall z ε,
            ‖(∑ q ∈ S, Polynomial.C (a q) * (e q).map (algebraMap ℝ ℂ)).eval w‖ ≤ B_f) →
          ‖(Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).eval z‖ ≤
            C * (1 + Λ) ^ (M - 1) * B_f := by
  have hC_all : ∀ m : ℕ, ∃ C_m : ℝ, 0 ≤ C_m ∧
      ∀ (fs : List (ℂ × ℂ)) (S : ℝ), 0 ≤ S → fs.length = m →
        (∀ f ∈ fs, ‖f.1‖ ≤ S ∧ ‖f.2‖ ≤ S) →
        ∀ k : ℕ, ∀ z ∈ Q, ‖(diffOpCoeff A B₁ fs k).eval z‖ ≤ C_m * S ^ m :=
    fun m => diffOpCoeff_deriv_bound A B₁ hQ m 0
  choose Cm hCm0 hCm using hC_all
  let C_base : ℝ := 1 + ∑ m ∈ Finset.range M, Cm m
  have hC_base_pos : 0 < C_base := by
    dsimp only [C_base]
    have : 0 ≤ ∑ m ∈ Finset.range M, Cm m := Finset.sum_nonneg fun m _ => hCm0 m
    linarith
  let C_cauchy : ℝ := ∑ k ∈ Finset.range (2 * M + 1), (Nat.factorial k : ℝ) / ε ^ k
  have hC_cauchy_pos : 0 < C_cauchy := by
    dsimp only [C_cauchy]
    have h0 : 0 ∈ Finset.range (2 * M + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle := Finset.single_le_sum (f := fun k => (Nat.factorial k : ℝ) / ε ^ k)
      (fun k _ => by positivity) h0
    have h1 : (Nat.factorial 0 : ℝ) / ε ^ 0 = 1 := by simp
    linarith
  let C : ℝ := C_base * (max (1 / c_gap) 1) ^ (M - 1) * C_cauchy
  have hC_pos : 0 < C := by
    dsimp only [C]
    have : 0 < max (1 / c_gap) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  refine ⟨C, hC_pos, fun S e lam a Λ hcard hΛ heig hlam hgap ℓ hℓ z hz B_f hBf hbound => ?_⟩
  let f : Polynomial ℂ := ∑ q ∈ S, Polynomial.C (a q) * (e q).map (algebraMap ℝ ℂ)
  -- Construct projector list over S.erase ℓ
  let others : List ℕ := (S.erase ℓ).toList
  have hlen_others : others.length = S.card - 1 := by
    dsimp only [others]
    rw [Finset.length_toList, Finset.card_erase_of_mem hℓ]
  have hlen_lt : others.length ≤ M - 1 := by omega
  let fs : List (ℂ × ℂ) := others.map fun q =>
    (((lam q : ℂ) / ((lam q : ℂ) - (lam ℓ : ℂ))), ((1 : ℂ) / ((lam q : ℂ) - (lam ℓ : ℂ))))
  have hfs_len : fs.length = others.length := List.length_map _
  -- Check projector identity: applyPolyOp A B₁ fs f = C (a ℓ) * (e ℓ).map
  have hproj : applyPolyOp A B₁ fs f = Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ) := by
    dsimp only [f]
    rw [applyPolyOp_sum, Finset.sum_eq_single ℓ]
    · rw [applyPolyOp_C_mul, applyPolyOp_eigen A B₁ fs _ (lam ℓ : ℂ) (heig ℓ hℓ)]
      have hprod1 : (fs.map fun g => g.1 - g.2 * (lam ℓ : ℂ)).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨g, hg, rfl⟩ := hx
        rw [List.mem_map] at hg
        obtain ⟨q, hq, rfl⟩ := hg
        have hq' : q ∈ S.erase ℓ := Finset.mem_toList.mp hq
        have hqne : q ≠ ℓ := (Finset.mem_erase.mp hq').1
        have hqS : q ∈ S := (Finset.mem_erase.mp hq').2
        have hdiff_ne : (lam q : ℂ) - (lam ℓ : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
          intro h0
          have := hgap q hqS ℓ hℓ hqne
          rw [h0, abs_zero] at this
          linarith
        dsimp only
        field_simp [hdiff_ne]
      rw [hprod1, map_one, one_mul]
    · intro q hqS hqne
      rw [applyPolyOp_C_mul, applyPolyOp_eigen A B₁ fs _ (lam q : ℂ) (heig q hqS)]
      have hprod0 : (fs.map fun g => g.1 - g.2 * (lam q : ℂ)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨(((lam q : ℂ) / ((lam q : ℂ) - (lam ℓ : ℂ))),
          ((1 : ℂ) / ((lam q : ℂ) - (lam ℓ : ℂ)))), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hqne, hqS⟩), rfl⟩
        · dsimp only
          have hdiff_ne : (lam q : ℂ) - (lam ℓ : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
            intro h0
            have := hgap q hqS ℓ hℓ hqne
            rw [h0, abs_zero] at this
            linarith
          field_simp [hdiff_ne]
          ring
      rw [hprod0, map_zero, zero_mul, mul_zero]
    · intro hnot; exact (hnot hℓ).elim
  -- Bound factor norms by S_bd := max (1 / c_gap) 1 * (1 + Λ)
  let S_bd : ℝ := max (1 / c_gap) 1 * (1 + Λ)
  have hS_bd_ge1 : 1 ≤ S_bd := by
    dsimp only [S_bd]
    have h1 : 1 ≤ max (1 / c_gap) 1 := le_max_right _ _
    nlinarith
  have hfs_bd : ∀ g ∈ fs, ‖g.1‖ ≤ S_bd ∧ ‖g.2‖ ≤ S_bd := by
    intro g hg
    rw [List.mem_map] at hg
    obtain ⟨q, hq, rfl⟩ := hg
    have hq' : q ∈ S.erase ℓ := Finset.mem_toList.mp hq
    have hqne : q ≠ ℓ := (Finset.mem_erase.mp hq').1
    have hqS : q ∈ S := (Finset.mem_erase.mp hq').2
    have hden_ge : c_gap ≤ ‖(lam q : ℂ) - (lam ℓ : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hgap q hqS ℓ hℓ hqne
    have hinv_le : ‖((lam q : ℂ) - (lam ℓ : ℂ))⁻¹‖ ≤ 1 / c_gap := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hc hden_ge
    have hlam_le : ‖(lam q : ℂ)‖ ≤ 1 + Λ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam q hqS).1]
      linarith [(hlam q hqS).2]
    constructor
    · dsimp only
      rw [div_eq_mul_inv, norm_mul]
      calc ‖(lam q : ℂ)‖ * ‖((lam q : ℂ) - (lam ℓ : ℂ))⁻¹‖
          ≤ (1 + Λ) * (1 / c_gap) := mul_le_mul hlam_le hinv_le (norm_nonneg _) (by linarith)
        _ ≤ (1 + Λ) * max (1 / c_gap) 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        _ = S_bd := by dsimp only [S_bd]; ring
    · dsimp only
      rw [one_div]
      calc ‖((lam q : ℂ) - (lam ℓ : ℂ))⁻¹‖ ≤ 1 / c_gap := hinv_le
        _ ≤ max (1 / c_gap) 1 := le_max_left _ _
        _ ≤ max (1 / c_gap) 1 * (1 + Λ) :=
            le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _)) (by linarith)
  -- Expand hproj via applyPolyOp_eq_sum_diffOpCoeff and apply Cauchy's derivative bound!
  rw [← hproj, applyPolyOp_eq_sum_diffOpCoeff]
  change ‖(Polynomial.evalRingHom z) (∑ k ∈ Finset.range (2 * fs.length + 1), _)‖ ≤ _
  rw [map_sum]
  have hM_pos : 0 < M := by
    have : 1 ≤ S.card := Finset.one_le_card.mpr ⟨ℓ, hℓ⟩
    omega
  have hCm_le : Cm fs.length ≤ C_base := by
    dsimp only [C_base]
    have hmem : fs.length ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := Cm) (fun m _ => hCm0 m) hmem
    linarith
  have hS_pow_le : S_bd ^ fs.length ≤ S_bd ^ (M - 1) :=
    pow_le_pow_right₀ hS_bd_ge1 (by omega)
  have hdiff_f : DiffContOnCl ℂ (fun w => f.eval w) (ball z ε) :=
    f.differentiable.differentiableOn.diffContOnCl
  have hsphere_f : ∀ w ∈ sphere z ε, ‖f.eval w‖ ≤ B_f := fun w hw =>
    hbound w (sphere_subset_closedBall hw)
  calc ‖∑ k ∈ Finset.range (2 * fs.length + 1),
        (diffOpCoeff A B₁ fs k * Polynomial.derivative^[k] f).eval z‖
      ≤ ∑ k ∈ Finset.range (2 * fs.length + 1),
          ‖(diffOpCoeff A B₁ fs k).eval z‖ * ‖(Polynomial.derivative^[k] f).eval z‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [eval_mul, norm_mul]
    _ ≤ ∑ k ∈ Finset.range (2 * fs.length + 1),
          (C_base * S_bd ^ (M - 1)) * ((Nat.factorial k : ℝ) * B_f / ε ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : ‖(diffOpCoeff A B₁ fs k).eval z‖ ≤ C_base * S_bd ^ (M - 1) :=
          (hCm fs.length fs S_bd (by linarith) rfl hfs_bd k z hz).trans
            (mul_le_mul hCm_le hS_pow_le (pow_nonneg (by linarith) _) hC_base_pos.le)
        have h2 : ‖(Polynomial.derivative^[k] f).eval z‖ ≤ (Nat.factorial k : ℝ) * B_f / ε ^ k := by
          have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hε hdiff_f hsphere_f
          rwa [iteratedDeriv_poly_eval] at this
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ ∑ k ∈ Finset.range (2 * M + 1),
          (C_base * S_bd ^ (M - 1)) * ((Nat.factorial k : ℝ) * B_f / ε ^ k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by omega)
        · intro k _ _; positivity
    _ = C * (1 + Λ) ^ (M - 1) * B_f := by
        dsimp only [C, S_bd, C_cauchy]
        rw [mul_pow]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

/-! ### 4. Iterated `bochnerOpC` has no zeroth-order term for `k ≥ 1` -/

/-- For `k ≥ 1`, `(bochnerOpC A B₁)^[k] p` is a linear combination of `p^{(l)}` for `1 ≤ l ≤ 2k`
(no `l = 0` term), with polynomial coefficients independent of `p`. -/
theorem iter_bochnerOpC_no_const (A B₁ : Polynomial ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ R : ℕ → Polynomial ℂ, ∀ p : Polynomial ℂ,
      (bochnerOpC A B₁)^[k] p =
        ∑ l ∈ Finset.Icc 1 (2 * k), R l * (Polynomial.derivative^[l] p) := by
  have hiter_all : ∀ (n : ℕ) (p : Polynomial ℂ),
      applyPolyOp A B₁ (List.replicate n (0, 1)) p = (bochnerOpC A B₁)^[n] p := by
    intro n
    induction n with
    | zero => intro p; simp [applyPolyOp]
    | succ n ihn =>
      intro p
      simp only [List.replicate_succ, applyPolyOp, map_zero, zero_mul, map_one, one_mul, zero_add]
      rw [ihn p, Function.iterate_succ_apply']
  have hzero0_all : ∀ n : ℕ, 1 ≤ n → diffOpCoeff A B₁ (List.replicate n (0, 1)) 0 = 0 := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ihm =>
      intro _
      simp only [List.replicate_succ, diffOpCoeff, map_zero, zero_mul, map_one, one_mul,
        zero_add, show ¬ 1 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, ↓reduceIte, add_zero]
      cases m with
      | zero => simp [diffOpCoeff, bochnerOpC]
      | succ r => rw [ihm (Nat.succ_pos r), bochnerOpC_zero]
  let fs : List (ℂ × ℂ) := List.replicate k (0, 1)
  refine ⟨diffOpCoeff A B₁ fs, fun p => ?_⟩
  rw [← hiter_all k p, applyPolyOp_eq_sum_diffOpCoeff]
  have hlen : fs.length = k := List.length_replicate
  rw [hlen, Finset.sum_range_succ']
  simp only [hzero0_all k hk, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 (2 * k) = (Finset.range (2 * k)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]

end SpechtDisk
