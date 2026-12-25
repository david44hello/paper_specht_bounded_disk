module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Classical Orthogonal Polynomial Bochner Systems

Proves that the three classical families of Corollary 1.2 satisfy `IsBochnerSystem`:
- Physicists' Hermite polynomials `physicistsHermite` (`A = 1`, `B₁ = -2 X`, `λ_ℓ = 2 ℓ`),
- Generalized Laguerre polynomials `genLaguerre α` for `α > -1`
  (`A = X`, `B₁ = (α + 1) - X`, `λ_ℓ = ℓ`),
- Classical Jacobi polynomials `jacobiPoly α β` for `α, β > -1`
  (`A = 1 - X²`, `B₁ = (β - α) - (α + β + 2) X`, `λ_ℓ = ℓ(ℓ + α + β + 1)`).

Also proves the Hermite quadrinomial specialization of Corollary 1.2(i) from `cor_1_2_hermite`.
-/

noncomputable section

open Polynomial Finset

namespace SpechtDisk

/-! ### 1. Physicists' Hermite polynomials -/

private lemma physicistsHermite_step (n : ℕ) :
    physicistsHermite (n + 2) =
      2 * Polynomial.X * physicistsHermite (n + 1) -
        Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n := rfl

private lemma physicistsHermite_ladder (n : ℕ) :
    (physicistsHermite (n + 1)).derivative =
      Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n ∧
    2 * Polynomial.X * physicistsHermite n - (physicistsHermite n).derivative =
      physicistsHermite (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp [physicistsHermite, map_ofNat]
    · simp [physicistsHermite]
  | succ n ih =>
    obtain ⟨hlower, hraise⟩ := ih
    constructor
    · rw [physicistsHermite_step n, derivative_sub, derivative_mul, derivative_mul,
        derivative_C_mul, derivative_ofNat, derivative_X, hlower]
      simp only [zero_mul, mul_one, zero_add, Nat.cast_add, Nat.cast_one]
      have hraise' := congrArg (fun p => Polynomial.C (2 * ((n : ℝ) + 1)) * p) hraise
      simp only [mul_sub, map_mul, map_add, map_ofNat, map_one] at hraise' ⊢
      linear_combination hraise'
    · rw [physicistsHermite_step n, hlower]

theorem physicistsHermite_derivative (n : ℕ) :
    (physicistsHermite (n + 1)).derivative =
      Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n :=
  (physicistsHermite_ladder n).1

theorem physicistsHermite_ode (n : ℕ) :
    (physicistsHermite n).derivative.derivative +
      (-2 * Polynomial.X) * (physicistsHermite n).derivative =
      -(Polynomial.C (2 * (n : ℝ)) * physicistsHermite n) := by
  have hdiff := congrArg Polynomial.derivative (physicistsHermite_ladder n).2
  rw [derivative_sub, derivative_mul, derivative_mul, derivative_ofNat, derivative_X,
    physicistsHermite_derivative] at hdiff
  simp only [zero_mul, mul_one, zero_add, Nat.cast_add, Nat.cast_one, map_mul, map_add,
    map_ofNat, map_one] at hdiff ⊢
  linear_combination -hdiff

theorem physicistsHermite_leadingCoeff_and_degree (n : ℕ) :
    (physicistsHermite n).degree = (n : WithBot ℕ) ∧
      (physicistsHermite n).leadingCoeff = (2 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [physicistsHermite]
  | one =>
    have hX : ((2 : Polynomial ℝ) * Polynomial.X).degree = (1 : WithBot ℕ) := by
      rw [← C_ofNat, degree_C_mul_X (by norm_num : (2 : ℝ) ≠ 0)]
    have hlc : ((2 : Polynomial ℝ) * Polynomial.X).leadingCoeff = 2 := by
      rw [← C_ofNat, leadingCoeff_C_mul_X]
    simpa [physicistsHermite] using And.intro hX hlc
  | more n ih0 ih1 =>
    rw [physicistsHermite_step n]
    have hdeg1 : (2 * Polynomial.X * physicistsHermite (n + 1)).degree =
        ((n + 2 : ℕ) : WithBot ℕ) := by
      have h2X : (2 * Polynomial.X : Polynomial ℝ).degree = (1 : WithBot ℕ) := by
        rw [← C_ofNat, degree_C_mul_X (by norm_num : (2 : ℝ) ≠ 0)]
      rw [degree_mul, h2X, ih1.1]
      norm_cast
      omega
    have hdeg2 : (Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n).degree <
        ((n + 2 : ℕ) : WithBot ℕ) := by
      calc (Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n).degree
          ≤ (Polynomial.C (2 * ((n + 1 : ℕ) : ℝ))).degree + (physicistsHermite n).degree :=
            degree_mul_le _ _
        _ ≤ 0 + (n : WithBot ℕ) := add_le_add degree_C_le (le_of_eq ih0.1)
        _ = (n : WithBot ℕ) := zero_add _
        _ < ((n + 2 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : n < n + 2)
    have hlt : (Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n).degree <
        (2 * Polynomial.X * physicistsHermite (n + 1)).degree := by
      rw [hdeg1]; exact hdeg2
    constructor
    · rw [degree_sub_eq_left_of_degree_lt hlt, hdeg1]
    · rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_mul, ih1.2]
      have hlc2X : (2 * Polynomial.X : Polynomial ℝ).leadingCoeff = 2 := by
        rw [← C_ofNat, leadingCoeff_C_mul_X]
      rw [hlc2X]
      ring

theorem physicistsHermite_degree (n : ℕ) :
    (physicistsHermite n).degree = (n : WithBot ℕ) :=
  (physicistsHermite_leadingCoeff_and_degree n).1

theorem isBochnerSystem_physicistsHermite :
    IsBochnerSystem physicistsHermite 1 (-2 * Polynomial.X) (fun ℓ => 2 * (ℓ : ℝ)) where
  degree_eq := physicistsHermite_degree
  eigen_eq := fun ℓ => by
    simpa [one_mul] using physicistsHermite_ode ℓ
  pos_interval := ⟨0, 1, by norm_num, fun x _ _ => by simp⟩
  lam_zero_nonneg := by simp
  spectral_gap := ⟨2, by norm_num, fun ℓ => by push_cast; linarith⟩

/-! ### 2. Generalized Laguerre polynomials -/

private lemma coeff_genLaguerre (α : ℝ) (n k : ℕ) :
    (genLaguerre α n).coeff k =
      if k ≤ n then
        ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * Ring.choose ((n : ℝ) + α) (n - k)
      else 0 := by
  unfold genLaguerre
  change (Polynomial.lcoeff ℝ k) (∑ j ∈ Finset.range (n + 1), _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk.symm]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbk : k ≠ b := fun h => hk (h ▸ hbn)
    simp [hbk]

theorem genLaguerre_degree (α : ℝ) (n : ℕ) :
    (genLaguerre α n).degree = (n : WithBot ℕ) := by
  have hle : (genLaguerre α n).degree ≤ (n : WithBot ℕ) := by
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hmn : ¬ m ≤ n := by
      have : n < m := by exact_mod_cast hm
      omega
    rw [coeff_genLaguerre, ite_eq_right hmn]
  have hne : (genLaguerre α n).coeff n ≠ 0 := by
    rw [coeff_genLaguerre, ite_eq_left le_rfl, Nat.sub_self, Ring.choose_zero_right, mul_one]
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact div_ne_zero hpow hfac
  exact le_antisymm hle (Polynomial.le_degree_of_ne_zero hne)

private lemma choose_succ_mul (x : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Ring.choose x (m + 1) = (x - (m : ℝ)) * Ring.choose x m := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hf, hm1]
  simp [nsmul_eq_mul]

theorem genLaguerre_ode (α : ℝ) (n : ℕ) :
    Polynomial.X * (genLaguerre α n).derivative.derivative +
      (Polynomial.C (α + 1) - Polynomial.X) * (genLaguerre α n).derivative =
      -(Polynomial.C (n : ℝ) * genLaguerre α n) := by
  ext k
  rw [sub_mul]
  simp only [coeff_add, coeff_sub, coeff_neg, coeff_C_mul]
  have hX1 : (Polynomial.X * (genLaguerre α n).derivative.derivative).coeff k =
      if k = 0 then 0 else ((k : ℝ) * ((k : ℝ) + 1)) * (genLaguerre α n).coeff (k + 1) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_X_mul, coeff_derivative, Nat.cast_add,
        Nat.cast_one]
      ring
  have hX2 : (Polynomial.X * (genLaguerre α n).derivative).coeff k =
      if k = 0 then 0 else (k : ℝ) * (genLaguerre α n).coeff k := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, coeff_X_mul, coeff_derivative, Nat.cast_add,
        Nat.cast_one]
      ring
  rw [hX1, hX2, coeff_derivative]
  by_cases hkn : k ≤ n
  · by_cases hlt : k < n
    · have hk1 : k + 1 ≤ n := hlt
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hch := choose_succ_mul ((n : ℝ) + α) (n - (k + 1))
      rw [← hsub] at hch
      have hcast : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]; ring
      have hcast2 : (((n - k : ℕ) : ℝ)) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hcast, hcast2] at hch
      have hck : (genLaguerre α n).coeff k =
          ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * Ring.choose ((n : ℝ) + α) (n - k) := by
        rw [coeff_genLaguerre, ite_eq_left hkn]
      have hck1 : (genLaguerre α n).coeff (k + 1) =
          ((-1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) *
            Ring.choose ((n : ℝ) + α) (n - (k + 1)) := by
        rw [coeff_genLaguerre, ite_eq_left hk1]
      rw [hck, hck1]
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfac1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [hfac1, pow_succ]
      have hch' : ((n : ℝ) - (k : ℝ)) * Ring.choose ((n : ℝ) + α) (n - k) =
          ((k : ℝ) + α + 1) * Ring.choose ((n : ℝ) + α) (n - (k + 1)) := by
        linear_combination hch
      cases k with
      | zero =>
        simp only [↓reduceIte, Nat.cast_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, one_mul, mul_one, sub_zero] at hch' ⊢
        linear_combination hch'
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hpow_m : (-1 : ℝ) ^ (m + 1) * (-1) = -((-1 : ℝ) ^ (m + 1)) := by ring
        rw [hpow_m]
        have hLHS_eq :
            (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) *
              (-((-1 : ℝ) ^ (m + 1)) / ((((m + 1 : ℕ) : ℝ) + 1) * (Nat.factorial (m + 1) : ℝ)) *
                Ring.choose ((n : ℝ) + α) (n - (m + 1 + 1))) +
            ((α + 1) * (-((-1 : ℝ) ^ (m + 1)) /
                ((((m + 1 : ℕ) : ℝ) + 1) * (Nat.factorial (m + 1) : ℝ)) *
                Ring.choose ((n : ℝ) + α) (n - (m + 1 + 1)) * (((m + 1 : ℕ) : ℝ) + 1)) -
              ((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) *
                Ring.choose ((n : ℝ) + α) (n - (m + 1)))) =
            ((-1 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
              (-((((m + 1 : ℕ) : ℝ) + α + 1) * Ring.choose ((n : ℝ) + α) (n - (m + 1 + 1))) -
                ((m + 1 : ℕ) : ℝ) * Ring.choose ((n : ℝ) + α) (n - (m + 1))) := by
          field_simp [hfac, hk1ne]
          ring
        have hRHS_eq :
            -((n : ℝ) * ((-1 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) *
                Ring.choose ((n : ℝ) + α) (n - (m + 1)))) =
            ((-1 : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
              (-((n : ℝ) * Ring.choose ((n : ℝ) + α) (n - (m + 1)))) := by ring
        rw [hLHS_eq, hRHS_eq]
        congr 1
        linarith [hch']
    · have hkeq : k = n := by omega
      subst hkeq
      have hck1 : (genLaguerre α k).coeff (k + 1) = 0 := by
        rw [coeff_genLaguerre, ite_eq_right (by omega)]
      rw [hck1]
      cases k with
      | zero => simp
      | succ m => simp
  · have hck : (genLaguerre α n).coeff k = 0 := by
      rw [coeff_genLaguerre, ite_eq_right hkn]
    have hck1 : (genLaguerre α n).coeff (k + 1) = 0 := by
      rw [coeff_genLaguerre, ite_eq_right (by omega)]
    rw [hck, hck1]
    cases k <;> simp

theorem isBochnerSystem_genLaguerre (α : ℝ) (_hα : -1 < α) :
    IsBochnerSystem (genLaguerre α) Polynomial.X (Polynomial.C (α + 1) - Polynomial.X)
      (fun ℓ => (ℓ : ℝ)) where
  degree_eq := genLaguerre_degree α
  eigen_eq := genLaguerre_ode α
  pos_interval := ⟨0, 1, by norm_num, fun x hx0 _ => by simpa using hx0⟩
  lam_zero_nonneg := by simp
  spectral_gap := ⟨1, by norm_num, fun ℓ => by push_cast; linarith⟩

/-! ### 3. Classical Jacobi polynomials -/

private lemma jacobiPoly_degree (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly α β n).degree = (n : WithBot ℕ) := by
  have hd1 : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)).natDegree ≤ 1 := by
    calc _ ≤ (Polynomial.C (1 / 2 : ℝ)).natDegree + (Polynomial.X - 1 : Polynomial ℝ).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + 1 := by
          simp only [natDegree_C, zero_add]
          exact (natDegree_sub_le Polynomial.X 1).trans (by simp)
      _ = 1 := zero_add 1
  have hd2 : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree ≤ 1 := by
    calc _ ≤ (Polynomial.C (1 / 2 : ℝ)).natDegree + (Polynomial.X + 1 : Polynomial ℝ).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + 1 := by
          simp only [natDegree_C, zero_add]
          exact (natDegree_add_le Polynomial.X 1).trans (by simp)
      _ = 1 := zero_add 1
  have hterm_le : ∀ k ∈ Finset.range (n + 1),
      (Polynomial.C (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) *
        (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k *
        (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k)).natDegree ≤ n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k).natDegree ≤ k :=
      (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left k hd1)
    have h2 : ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k)).natDegree ≤ n - k :=
      (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (n - k) hd2)
    calc _ ≤ (Polynomial.C (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) *
              (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k).natDegree +
              ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k)).natDegree :=
          natDegree_mul_le
      _ ≤ ((Polynomial.C (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k)).natDegree +
            ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k).natDegree) +
            ((Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k)).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ (0 + k) + (n - k) := by
          rw [natDegree_C]
          omega
      _ = n := by omega
  have hle : (jacobiPoly α β n).degree ≤ (n : WithBot ℕ) :=
    natDegree_le_iff_degree_le.mp (natDegree_sum_le_of_forall_le _ _ hterm_le)
  have hcoeff_n : (jacobiPoly α β n).coeff n =
      (1 / 2 : ℝ) ^ n * Ring.choose (2 * (n : ℝ) + α + β) n := by
    unfold jacobiPoly
    change (Polynomial.lcoeff ℝ n) (∑ k ∈ Finset.range (n + 1), _) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm_coeff : ∀ k ∈ Finset.range (n + 1),
        (Polynomial.C (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) *
          (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k *
          (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k)).coeff n =
        (1 / 2 : ℝ) ^ n * (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmon1 : ((Polynomial.X - 1 : Polynomial ℝ) ^ k).Monic := (monic_X_sub_C 1).pow k
      have hmon2 : ((Polynomial.X + 1 : Polynomial ℝ) ^ (n - k)).Monic :=
        (monic_X_add_C 1).pow (n - k)
      have hdeg1 : ((Polynomial.X - 1 : Polynomial ℝ) ^ k).natDegree = k := by
        rw [natDegree_pow, ← map_one Polynomial.C, natDegree_X_sub_C, mul_one]
      have hdeg2 : ((Polynomial.X + 1 : Polynomial ℝ) ^ (n - k)).natDegree = n - k := by
        rw [natDegree_pow, ← map_one Polynomial.C, natDegree_X_add_C, mul_one]
      have hprod_mon :
          (((Polynomial.X - 1 : Polynomial ℝ) ^ k) * ((Polynomial.X + 1 : Polynomial ℝ) ^ (n - k))).Monic :=
        hmon1.mul hmon2
      have hprod_deg :
          (((Polynomial.X - 1 : Polynomial ℝ) ^ k) * ((Polynomial.X + 1 : Polynomial ℝ) ^ (n - k))).natDegree = n := by
        rw [hmon1.natDegree_mul hmon2, hdeg1, hdeg2]
        omega
      have hrew :
          Polynomial.C (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) *
            (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) ^ k *
            (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) ^ (n - k) =
          Polynomial.C ((1 / 2 : ℝ) ^ n *
              (Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k)) *
            ((Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (n - k)) := by
        rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
        have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n - k) = (1 / 2 : ℝ) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        rw [← hpow]
        simp only [map_mul]
        ring
      have hcoeff_prod :
          (((Polynomial.X - 1 : Polynomial ℝ) ^ k * (Polynomial.X + 1 : Polynomial ℝ) ^ (n - k)).coeff n) = 1 := by
        have h1 := hprod_mon.leadingCoeff
        rw [Polynomial.leadingCoeff, hprod_deg] at h1
        exact h1
      rw [hrew, coeff_C_mul, hcoeff_prod, mul_one]
    rw [Finset.sum_congr rfl hterm_coeff, ← Finset.mul_sum]
    congr 1
    -- Chu-Vandermonde from Ring.descPochhammer_smeval_add + Ring.choose_eq_smul
    have hvand : Ring.choose (2 * (n : ℝ) + α + β) n =
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k := by
      have hadd : 2 * (n : ℝ) + α + β = ((n : ℝ) + α) + ((n : ℝ) + β) := by ring
      rw [hadd, Ring.choose_eq_smul, smul_eq_mul,
        Ring.descPochhammer_smeval_add n (Commute.all _ _),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (Nat.choose n i : ℝ) *
            ((descPochhammer ℤ i).smeval ((n : ℝ) + α) * (descPochhammer ℤ j).smeval ((n : ℝ) + β))),
        Finset.mul_sum,
        ← Finset.sum_range_reflect (fun k => Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k) (n + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := by omega
      rw [h1, h2]
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul]
      have hch := Nat.choose_mul_factorial_mul_factorial hkn
      have hchR : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
          (Nat.factorial n : ℝ) := by exact_mod_cast hch
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfnk : (Nat.factorial (n - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      field_simp [hfn, hfk, hfnk]
      linear_combination ((descPochhammer ℤ k).smeval ((n : ℝ) + α) *
        (descPochhammer ℤ (n - k)).smeval ((n : ℝ) + β)) * hchR
    exact hvand.symm
  have hch_pos : 0 < Ring.choose (2 * (n : ℝ) + α + β) n := by
    have hsmeval_gen : ∀ (x : ℝ) (m : ℕ),
        (descPochhammer ℤ m).smeval x = ∏ j ∈ Finset.range m, (x - (j : ℝ)) := by
      intro x m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ, ih]
        simp [nsmul_eq_mul]
    rw [Ring.choose_eq_smul, smul_eq_mul, hsmeval_gen]
    apply mul_pos
    · exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
    · apply Finset.prod_pos
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hjr : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
      linarith
  have hne : (jacobiPoly α β n).coeff n ≠ 0 := by
    rw [hcoeff_n]
    exact ne_of_gt (mul_pos (by positivity) hch_pos)
  exact le_antisymm hle (Polynomial.le_degree_of_ne_zero hne)

theorem jacobiPoly_ode (α β : ℝ) (n : ℕ) :
    (1 - Polynomial.X ^ 2) * (jacobiPoly α β n).derivative.derivative +
      (Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X) *
        (jacobiPoly α β n).derivative =
      -(Polynomial.C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiPoly α β n) := by
  let u : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)
  let v : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)
  have hC12 : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = (1 : Polynomial ℝ) := by
    rw [← map_add]; norm_num
  have huv_sub : v - u = 1 := by
    dsimp only [u, v]
    linear_combination hC12
  have huv_add : v + u = Polynomial.X := by
    dsimp only [u, v]
    linear_combination Polynomial.X * hC12
  have h1mX2 : (1 : Polynomial ℝ) - Polynomial.X ^ 2 = -4 * u * v := by
    have hsq : (1 : Polynomial ℝ) - Polynomial.X ^ 2 = (1 - Polynomial.X) * (1 + Polynomial.X) := by ring
    rw [hsq, ← huv_add, ← huv_sub]
    ring
  have hB1 : Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X =
      -2 * Polynomial.C (α + 1) * v - 2 * Polynomial.C (β + 1) * u := by
    rw [← huv_add]
    have hC : Polynomial.C (β - α) = Polynomial.C (β - α) * (v - u) := by rw [huv_sub, mul_one]
    rw [hC]
    simp only [map_sub, map_add, map_ofNat, map_one]
    ring
  have hdu : u.derivative = Polynomial.C (1 / 2 : ℝ) := by
    dsimp only [u]
    simp [derivative_mul, derivative_sub]
  have hdv : v.derivative = Polynomial.C (1 / 2 : ℝ) := by
    dsimp only [v]
    simp [derivative_mul, derivative_add]
  -- Clean power-derivative identities avoiding k - 2:
  have hu_mul_d (k : ℕ) : u * (u ^ k).derivative = Polynomial.C ((k : ℝ) / 2) * u ^ k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_pow, hdu, pow_succ]
      simp only [Nat.add_sub_cancel]
      have hC : Polynomial.C (((k + 1 : ℕ) : ℝ) / 2) =
          Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.C (1 / 2 : ℝ) := by
        rw [← map_mul]; congr 1; ring
      rw [hC]; ring
  have hv_mul_d (j : ℕ) : v * (v ^ j).derivative = Polynomial.C ((j : ℝ) / 2) * v ^ j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [derivative_pow, hdv, pow_succ]
      simp only [Nat.add_sub_cancel]
      have hC : Polynomial.C (((j + 1 : ℕ) : ℝ) / 2) =
          Polynomial.C ((j + 1 : ℕ) : ℝ) * Polynomial.C (1 / 2 : ℝ) := by
        rw [← map_mul]; congr 1; ring
      rw [hC]; ring
  have hu_mul_d2 (k : ℕ) : u * (u ^ k).derivative.derivative =
      Polynomial.C ((k : ℝ) * ((k : ℝ) - 1) / 4) * u ^ (k - 1) := by
    rcases k with _ | _ | k
    · simp
    · simp [hdu]
    · rw [derivative_pow, hdu, derivative_mul, derivative_mul, derivative_pow, hdu]
      simp only [derivative_C, Nat.add_sub_cancel, zero_mul, zero_add, mul_zero, add_zero,
        pow_succ]
      have hC : Polynomial.C (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) / 4) =
          Polynomial.C ((k + 1 + 1 : ℕ) : ℝ) * Polynomial.C ((k + 1 : ℕ) : ℝ) *
            (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1; push_cast; ring
      rw [hC]; ring
  have hv_mul_d2 (j : ℕ) : v * (v ^ j).derivative.derivative =
      Polynomial.C ((j : ℝ) * ((j : ℝ) - 1) / 4) * v ^ (j - 1) := by
    rcases j with _ | _ | j
    · simp
    · simp [hdv]
    · rw [derivative_pow, hdv, derivative_mul, derivative_mul, derivative_pow, hdv]
      simp only [derivative_C, Nat.add_sub_cancel, zero_mul, zero_add, mul_zero, add_zero,
        pow_succ]
      have hC : Polynomial.C (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) / 4) =
          Polynomial.C ((j + 1 + 1 : ℕ) : ℝ) * Polynomial.C ((j + 1 : ℕ) : ℝ) *
            (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1; push_cast; ring
      rw [hC]; ring
  have hT_basis (k j : ℕ) :
      (1 - Polynomial.X ^ 2) * (u ^ k * v ^ j).derivative.derivative +
        (Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X) *
          (u ^ k * v ^ j).derivative =
      -(Polynomial.C ((k : ℝ) * ((k : ℝ) + α)) * (u ^ (k - 1) * v ^ (j + 1))) -
      (Polynomial.C ((j : ℝ) * ((j : ℝ) + β)) * (u ^ (k + 1) * v ^ (j - 1))) -
      (Polynomial.C (2 * (k : ℝ) * (j : ℝ) + (k : ℝ) * (β + 1) + (j : ℝ) * (α + 1)) *
        (u ^ k * v ^ j)) := by
    rw [h1mX2, hB1]
    have hd1 : (u ^ k * v ^ j).derivative =
        (u ^ k).derivative * v ^ j + u ^ k * (v ^ j).derivative := derivative_mul
    have hd2 : (u ^ k * v ^ j).derivative.derivative =
        (u ^ k).derivative.derivative * v ^ j +
        2 * (u ^ k).derivative * (v ^ j).derivative +
        u ^ k * (v ^ j).derivative.derivative := by
      rw [hd1, derivative_add, derivative_mul, derivative_mul]; ring
    have hterm1 : -4 * u * v * ((u ^ k).derivative.derivative * v ^ j) =
        -(Polynomial.C ((k : ℝ) * ((k : ℝ) - 1)) * (u ^ (k - 1) * v ^ (j + 1))) := by
      have h1 : -4 * u * v * ((u ^ k).derivative.derivative * v ^ j) =
          (-4 : Polynomial ℝ) * (u * (u ^ k).derivative.derivative) * (v ^ j * v) := by ring
      rw [h1, hu_mul_d2, ← pow_succ]
      have hC : (-4 : Polynomial ℝ) * Polynomial.C ((k : ℝ) * ((k : ℝ) - 1) / 4) =
          -Polynomial.C ((k : ℝ) * ((k : ℝ) - 1)) := by
        rw [show (-4 : Polynomial ℝ) = Polynomial.C (-4) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_neg]
        congr 1; ring
      rw [← mul_assoc, hC]; ring
    have hterm2 : -4 * u * v * (2 * (u ^ k).derivative * (v ^ j).derivative) =
        -(Polynomial.C (2 * (k : ℝ) * (j : ℝ)) * (u ^ k * v ^ j)) := by
      have h1 : -4 * u * v * (2 * (u ^ k).derivative * (v ^ j).derivative) =
          (-8 : Polynomial ℝ) * (u * (u ^ k).derivative) * (v * (v ^ j).derivative) := by ring
      rw [h1, hu_mul_d, hv_mul_d]
      have hC : (-8 : Polynomial ℝ) * Polynomial.C ((k : ℝ) / 2) * Polynomial.C ((j : ℝ) / 2) =
          -Polynomial.C (2 * (k : ℝ) * (j : ℝ)) := by
        rw [show (-8 : Polynomial ℝ) = Polynomial.C (-8) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_mul, ← map_neg]
        congr 1; ring
      linear_combination (u ^ k * v ^ j) * hC
    have hterm3 : -4 * u * v * (u ^ k * (v ^ j).derivative.derivative) =
        -(Polynomial.C ((j : ℝ) * ((j : ℝ) - 1)) * (u ^ (k + 1) * v ^ (j - 1))) := by
      have h1 : -4 * u * v * (u ^ k * (v ^ j).derivative.derivative) =
          (-4 : Polynomial ℝ) * (v * (v ^ j).derivative.derivative) * (u ^ k * u) := by ring
      rw [h1, hv_mul_d2, ← pow_succ]
      have hC : (-4 : Polynomial ℝ) * Polynomial.C ((j : ℝ) * ((j : ℝ) - 1) / 4) =
          -Polynomial.C ((j : ℝ) * ((j : ℝ) - 1)) := by
        rw [show (-4 : Polynomial ℝ) = Polynomial.C (-4) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_neg]
        congr 1; ring
      rw [← mul_assoc, hC]; ring
    have hB_u1 : (-2 * Polynomial.C (α + 1) * v) * ((u ^ k).derivative * v ^ j) =
        -(Polynomial.C ((k : ℝ) * (α + 1)) * (u ^ (k - 1) * v ^ (j + 1))) := by
      rw [derivative_pow, hdu, pow_succ]
      have hC : (-2 : Polynomial ℝ) * Polynomial.C (α + 1) * Polynomial.C (k : ℝ) * Polynomial.C (1 / 2 : ℝ) =
          -Polynomial.C ((k : ℝ) * (α + 1)) := by
        rw [show (-2 : Polynomial ℝ) = Polynomial.C (-2) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_mul, ← map_mul, ← map_neg]
        congr 1; ring
      linear_combination (u ^ (k - 1) * v ^ j * v) * hC
    have hB_v1 : (-2 * Polynomial.C (α + 1) * v) * (u ^ k * (v ^ j).derivative) =
        -(Polynomial.C ((j : ℝ) * (α + 1)) * (u ^ k * v ^ j)) := by
      have h1 : (-2 * Polynomial.C (α + 1) * v) * (u ^ k * (v ^ j).derivative) =
          (-2 * Polynomial.C (α + 1)) * (v * (v ^ j).derivative) * u ^ k := by ring
      rw [h1, hv_mul_d]
      have hC : (-2 : Polynomial ℝ) * Polynomial.C (α + 1) * Polynomial.C ((j : ℝ) / 2) =
          -Polynomial.C ((j : ℝ) * (α + 1)) := by
        rw [show (-2 : Polynomial ℝ) = Polynomial.C (-2) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_mul, ← map_neg]
        congr 1; ring
      linear_combination (u ^ k * v ^ j) * hC
    have hB_u2 : (-2 * Polynomial.C (β + 1) * u) * ((u ^ k).derivative * v ^ j) =
        -(Polynomial.C ((k : ℝ) * (β + 1)) * (u ^ k * v ^ j)) := by
      have h1 : (-2 * Polynomial.C (β + 1) * u) * ((u ^ k).derivative * v ^ j) =
          (-2 * Polynomial.C (β + 1)) * (u * (u ^ k).derivative) * v ^ j := by ring
      rw [h1, hu_mul_d]
      have hC : (-2 : Polynomial ℝ) * Polynomial.C (β + 1) * Polynomial.C ((k : ℝ) / 2) =
          -Polynomial.C ((k : ℝ) * (β + 1)) := by
        rw [show (-2 : Polynomial ℝ) = Polynomial.C (-2) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_mul, ← map_neg]
        congr 1; ring
      linear_combination (u ^ k * v ^ j) * hC
    have hB_v2 : (-2 * Polynomial.C (β + 1) * u) * (u ^ k * (v ^ j).derivative) =
        -(Polynomial.C ((j : ℝ) * (β + 1)) * (u ^ (k + 1) * v ^ (j - 1))) := by
      rw [derivative_pow, hdv, pow_succ]
      have hC : (-2 : Polynomial ℝ) * Polynomial.C (β + 1) * Polynomial.C (j : ℝ) * Polynomial.C (1 / 2 : ℝ) =
          -Polynomial.C ((j : ℝ) * (β + 1)) := by
        rw [show (-2 : Polynomial ℝ) = Polynomial.C (-2) by rw [map_neg, map_ofNat],
          ← map_mul, ← map_mul, ← map_mul, ← map_neg]
        congr 1; ring
      linear_combination (u ^ k * u * v ^ (j - 1)) * hC
    have hsum_all :
        -4 * u * v * (u ^ k * v ^ j).derivative.derivative +
          (-2 * Polynomial.C (α + 1) * v - 2 * Polynomial.C (β + 1) * u) *
            (u ^ k * v ^ j).derivative =
        (-4 * u * v * ((u ^ k).derivative.derivative * v ^ j) +
          (-2 * Polynomial.C (α + 1) * v) * ((u ^ k).derivative * v ^ j)) +
        (-4 * u * v * (u ^ k * (v ^ j).derivative.derivative) +
          (-2 * Polynomial.C (β + 1) * u) * (u ^ k * (v ^ j).derivative)) +
        (-4 * u * v * (2 * (u ^ k).derivative * (v ^ j).derivative) +
          (-2 * Polynomial.C (β + 1) * u) * ((u ^ k).derivative * v ^ j) +
          (-2 * Polynomial.C (α + 1) * v) * (u ^ k * (v ^ j).derivative)) := by
      rw [hd2, hd1]; ring
    rw [hsum_all, hterm1, hterm2, hterm3, hB_u1, hB_v1, hB_u2, hB_v2]
    have hc1 : Polynomial.C ((k : ℝ) * ((k : ℝ) - 1)) + Polynomial.C ((k : ℝ) * (α + 1)) =
        Polynomial.C ((k : ℝ) * ((k : ℝ) + α)) := by rw [← map_add]; congr 1; ring
    have hc2 : Polynomial.C ((j : ℝ) * ((j : ℝ) - 1)) + Polynomial.C ((j : ℝ) * (β + 1)) =
        Polynomial.C ((j : ℝ) * ((j : ℝ) + β)) := by rw [← map_add]; congr 1; ring
    have hc3 : Polynomial.C (2 * (k : ℝ) * (j : ℝ)) + Polynomial.C ((k : ℝ) * (β + 1)) +
        Polynomial.C ((j : ℝ) * (α + 1)) =
        Polynomial.C (2 * (k : ℝ) * (j : ℝ) + (k : ℝ) * (β + 1) + (j : ℝ) * (α + 1)) := by
      rw [← map_add, ← map_add]
    linear_combination -(u ^ (k - 1) * v ^ (j + 1)) * hc1 -
      (u ^ (k + 1) * v ^ (j - 1)) * hc2 - (u ^ k * v ^ j) * hc3
  let c : ℕ → ℝ := fun k => Ring.choose ((n : ℝ) + α) (n - k) * Ring.choose ((n : ℝ) + β) k
  have hjac : jacobiPoly α β n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * (u ^ k * v ^ (n - k)) := by
    unfold jacobiPoly
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c, u, v]; ring
  rw [hjac]
  simp only [derivative_sum, Finset.mul_sum, derivative_C_mul]
  rw [← Finset.sum_add_distrib]
  have hsum_step :
      ∑ k ∈ Finset.range (n + 1),
        ((1 - Polynomial.X ^ 2) * (Polynomial.C (c k) * (u ^ k * v ^ (n - k)).derivative.derivative) +
         (Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X) *
          (Polynomial.C (c k) * (u ^ k * v ^ (n - k)).derivative)) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (c k) *
          (-(Polynomial.C ((k : ℝ) * ((k : ℝ) + α)) * (u ^ (k - 1) * v ^ (n - k + 1))) -
           (Polynomial.C (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β)) *
              (u ^ (k + 1) * v ^ (n - k - 1))) -
           (Polynomial.C (2 * (k : ℝ) * ((n - k : ℕ) : ℝ) + (k : ℝ) * (β + 1) +
              ((n - k : ℕ) : ℝ) * (α + 1)) * (u ^ k * v ^ (n - k)))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hT_basis k (n - k)]
    ring
  rw [hsum_step]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (c k) *
          (-(Polynomial.C ((k : ℝ) * ((k : ℝ) + α)) * (u ^ (k - 1) * v ^ (n - k + 1))) -
           (Polynomial.C (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β)) *
              (u ^ (k + 1) * v ^ (n - k - 1))) -
           (Polynomial.C (2 * (k : ℝ) * ((n - k : ℕ) : ℝ) + (k : ℝ) * (β + 1) +
              ((n - k : ℕ) : ℝ) * (α + 1)) * (u ^ k * v ^ (n - k)))) =
      -(∑ k ∈ Finset.range (n + 1),
          Polynomial.C (c k * ((k : ℝ) * ((k : ℝ) + α))) * (u ^ (k - 1) * v ^ (n - k + 1))) -
       (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (c k * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β))) *
            (u ^ (k + 1) * v ^ (n - k - 1))) -
       (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (c k * (2 * (k : ℝ) * ((n - k : ℕ) : ℝ) + (k : ℝ) * (β + 1) +
              ((n - k : ℕ) : ℝ) * (α + 1))) * (u ^ k * v ^ (n - k))) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul]; ring
  rw [hsplit]
  have hS1 :
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (c k * ((k : ℝ) * ((k : ℝ) + α))) * (u ^ (k - 1) * v ^ (n - k + 1)) =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (c m * (((n - m : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) + β))) *
          (u ^ m * v ^ (n - m)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have h1 : m + 1 - 1 = m := by omega
    have h2 : n - (m + 1) + 1 = n - m := by omega
    rw [h1, h2]
    congr 2
    dsimp only [c]
    have hch1 := choose_succ_mul ((n : ℝ) + β) m
    have hch2 := choose_succ_mul ((n : ℝ) + α) (n - (m + 1))
    rw [h2] at hch2
    have hcast1 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hmn)]; push_cast; ring
    have hcast2 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hmn)
    rw [hcast1, hcast2] at hch2
    rw [hcast2]
    have hprod :
        Ring.choose ((n : ℝ) + α) (n - (m + 1)) *
          (((m + 1 : ℕ) : ℝ) * Ring.choose ((n : ℝ) + β) (m + 1)) *
          (((m + 1 : ℕ) : ℝ) + α) =
        (((n : ℝ) - (m : ℝ)) * Ring.choose ((n : ℝ) + α) (n - m)) *
          Ring.choose ((n : ℝ) + β) m * ((n : ℝ) - (m : ℝ) + β) := by
      rw [hch1, hch2]; push_cast; ring
    push_cast at hprod ⊢
    linear_combination hprod
  have hS2 :
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (c k * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) + β))) *
          (u ^ (k + 1) * v ^ (n - k - 1)) =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (c m * ((m : ℝ) * ((m : ℝ) + α))) * (u ^ m * v ^ (n - m)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, map_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have h1 : n - k - 1 = n - (k + 1) := by omega
    rw [h1]
    congr 2
    dsimp only [c]
    have hch1 := choose_succ_mul ((n : ℝ) + β) k
    have hch2 := choose_succ_mul ((n : ℝ) + α) (n - (k + 1))
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [hsub] at hch2
    have hcast1 : ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hkn)]; push_cast; ring
    have hcast2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkn)
    rw [hcast1, hcast2] at hch2
    rw [hcast2]
    have hprod :
        (((n : ℝ) - (k : ℝ)) * Ring.choose ((n : ℝ) + α) (n - k)) *
          Ring.choose ((n : ℝ) + β) k * ((n : ℝ) - (k : ℝ) + β) =
        Ring.choose ((n : ℝ) + α) (n - (k + 1)) *
          (((k + 1 : ℕ) : ℝ) * Ring.choose ((n : ℝ) + β) (k + 1)) *
          (((k + 1 : ℕ) : ℝ) + α) := by
      rw [hch1, hch2]; push_cast; ring
    push_cast at hprod ⊢
    linear_combination hprod
  rw [hS1, hS2]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
  rw [hcast]
  have hC : -(Polynomial.C (c m * (((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) + β)))) -
      Polynomial.C (c m * ((m : ℝ) * ((m : ℝ) + α))) -
      Polynomial.C (c m * (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) + (m : ℝ) * (β + 1) +
        ((n : ℝ) - (m : ℝ)) * (α + 1))) =
      -(Polynomial.C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * Polynomial.C (c m)) := by
    rw [← map_mul, ← map_neg, ← map_neg, ← map_sub, ← map_sub]
    congr 1; ring
  linear_combination (u ^ m * v ^ (n - m)) * hC

theorem isBochnerSystem_jacobiPoly (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    IsBochnerSystem (jacobiPoly α β)
      (1 - Polynomial.X ^ 2)
      (Polynomial.C (β - α) - Polynomial.C (α + β + 2) * Polynomial.X)
      (fun ℓ => (ℓ : ℝ) * ((ℓ : ℝ) + α + β + 1)) where
  degree_eq := jacobiPoly_degree α β hα hβ
  eigen_eq := jacobiPoly_ode α β
  pos_interval := ⟨-1, 1, by norm_num, fun x hx1 hx2 => by
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    nlinarith⟩
  lam_zero_nonneg := by simp
  spectral_gap := ⟨α + β + 2, by linarith, fun ℓ => by
    push_cast
    have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    nlinarith⟩

/-! ### 4. Quadrinomial specialization from Corollary 1.2(i) -/

theorem cor_1_2_hermite_quadrinomial_of_hermite
    (hH : ∃ R : ℝ, 0 < R ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → 1 ≤ r → r ≤ 1 →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ (1 / 2 : ℝ)) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ 2 → StrictMono n → (∀ a : Fin t, r < n a) →
          r ≤ rootCountInBall
            (p + ∑ a : Fin t,
              Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ)) 0 R) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (n m : ℕ) (a b : ℂ), 2 ≤ n → 2 ≤ m →
        ∃ z : ℂ, ‖z‖ < R ∧ |z.im| < R ∧
          (1 + 2 * Polynomial.X +
            Polynomial.C a * (physicistsHermite n).map (algebraMap ℝ ℂ) +
            Polynomial.C b * (physicistsHermite m).map (algebraMap ℝ ℂ)).eval z = 0 := by
  obtain ⟨R, hRpos, hR⟩ := hH
  refine ⟨R, hRpos, fun n m a b hn hm => ?_⟩
  let p : Polynomial ℂ := Polynomial.X + Polynomial.C (1 / 2 : ℂ)
  have hp_monic : p.Monic := monic_X_add_C (1 / 2 : ℂ)
  have hp_deg : p.natDegree = 1 := natDegree_X_add_C (1 / 2 : ℂ)
  have hp_roots : ∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    simp only [p, eval_add, eval_X, eval_C] at hz
    have hzeq : z = -(1 / 2 : ℂ) := eq_neg_of_add_eq_zero_left hz
    rw [hzeq, norm_neg]
    norm_num
  have extract_root : ∀ (F : Polynomial ℂ), 1 ≤ rootCountInBall F 0 R →
      ∃ z : ℂ, ‖z‖ < R ∧ |z.im| < R ∧ F.eval z = 0 := by
    intro F hF
    unfold rootCountInBall at hF
    have hpos : 0 < (F.roots.filter (fun z : ℂ => ‖z - 0‖ < R)).card := by omega
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    rw [Multiset.mem_filter] at hz
    have hnorm : ‖z‖ < R := by simpa using hz.2
    have him : |z.im| < R := (Complex.abs_im_le_norm z).trans_lt hnorm
    have hne : F ≠ 0 := by
      intro h0
      rw [h0, roots_zero] at hz
      exact Multiset.notMem_zero z hz.1
    exact ⟨z, hnorm, him, (mem_roots hne).mp hz.1⟩
  let Q : Polynomial ℂ :=
    1 + 2 * Polynomial.X +
      Polynomial.C a * (physicistsHermite n).map (algebraMap ℝ ℂ) +
      Polynomial.C b * (physicistsHermite m).map (algebraMap ℝ ℂ)
  have hscale : ∀ (F : Polynomial ℂ), Q = Polynomial.C 2 * F →
      1 ≤ rootCountInBall F 0 R → ∃ z : ℂ, ‖z‖ < R ∧ |z.im| < R ∧ Q.eval z = 0 := by
    intro F hQF hcnt
    obtain ⟨z, hz1, hz2, hz3⟩ := extract_root F hcnt
    refine ⟨z, hz1, hz2, ?_⟩
    rw [hQF, eval_mul, hz3, mul_zero]
  rcases lt_trichotomy n m with hnm | hnm | hmn
  · let F := p + ∑ i : Fin 2,
      Polynomial.C (![a / 2, b / 2] i) * (physicistsHermite (![n, m] i)).map (algebraMap ℝ ℂ)
    apply hscale F
    · simp only [F, Q, p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h21 : Polynomial.C (2 : ℂ) * Polynomial.C (1 / 2 : ℂ) = 1 := by
        rw [← map_mul]; norm_num
      have h2a : Polynomial.C (2 : ℂ) * Polynomial.C (a / 2) = Polynomial.C a := by
        rw [← map_mul]; congr 1; ring
      have h2b : Polynomial.C (2 : ℂ) * Polynomial.C (b / 2) = Polynomial.C b := by
        rw [← map_mul]; congr 1; ring
      simp only [mul_add, ← mul_assoc, h21, h2a, h2b]
      simp only [map_ofNat]
      ring
    · exact hR p 1 hp_monic hp_deg le_rfl le_rfl hp_roots 2 ![n, m] ![a / 2, b / 2] le_rfl
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
        (by intro i; fin_cases i <;> simp <;> omega)
  · subst hnm
    let F := p + ∑ i : Fin 1,
      Polynomial.C (![(a + b) / 2] i) * (physicistsHermite (![n] i)).map (algebraMap ℝ ℂ)
    apply hscale F
    · simp only [F, Q, p, Fin.sum_univ_one, Matrix.cons_val_zero]
      have h21 : Polynomial.C (2 : ℂ) * Polynomial.C (1 / 2 : ℂ) = 1 := by
        rw [← map_mul]; norm_num
      have h2ab : Polynomial.C (2 : ℂ) * Polynomial.C ((a + b) / 2) = Polynomial.C a + Polynomial.C b := by
        rw [← map_mul, ← map_add]; congr 1; ring
      simp only [mul_add, ← mul_assoc, h21, h2ab]
      simp only [map_ofNat]
      ring
    · exact hR p 1 hp_monic hp_deg le_rfl le_rfl hp_roots 1 ![n] ![(a + b) / 2] (by omega)
        (by intro i j hij; fin_cases i; fin_cases j; simp at hij)
        (by intro i; fin_cases i; simp; omega)
  · let F := p + ∑ i : Fin 2,
      Polynomial.C (![b / 2, a / 2] i) * (physicistsHermite (![m, n] i)).map (algebraMap ℝ ℂ)
    apply hscale F
    · simp only [F, Q, p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h21 : Polynomial.C (2 : ℂ) * Polynomial.C (1 / 2 : ℂ) = 1 := by
        rw [← map_mul]; norm_num
      have h2a : Polynomial.C (2 : ℂ) * Polynomial.C (a / 2) = Polynomial.C a := by
        rw [← map_mul]; congr 1; ring
      have h2b : Polynomial.C (2 : ℂ) * Polynomial.C (b / 2) = Polynomial.C b := by
        rw [← map_mul]; congr 1; ring
      simp only [mul_add, ← mul_assoc, h21, h2a, h2b]
      simp only [map_ofNat]
      ring
    · exact hR p 1 hp_monic hp_deg le_rfl le_rfl hp_roots 2 ![m, n] ![b / 2, a / 2] le_rfl
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
        (by intro i; fin_cases i <;> simp <;> omega)

end SpechtDisk
