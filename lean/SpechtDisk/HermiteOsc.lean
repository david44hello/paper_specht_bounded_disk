module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.ClassicalOrtho
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

@[expose] public section

/-!
# Normalized Hermite Oscillator Estimates (Lemma 3.1)

Defines the normalized physicists' Hermite polynomials `phiHerm ℓ`, establishes the Volterra
integral equation and Grönwall remainder bound on compact disks, and proves parts (i), (ii),
and (iii) of Lemma 3.1 (`lem:hermite-osc`).
-/

noncomputable section

open Polynomial Metric Filter Complex Real MeasureTheory
open scoped Topology

namespace SpechtDisk

/-- Frequency parameter `k_ℓ = √(2 ℓ + 1) ≥ 1`. -/
def kHerm (ℓ : ℕ) : ℝ := Real.sqrt (2 * (ℓ : ℝ) + 1)

lemma one_le_kHerm (ℓ : ℕ) : 1 ≤ kHerm ℓ := by
  unfold kHerm
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  linarith

lemma kHerm_pos (ℓ : ℕ) : 0 < kHerm ℓ := lt_of_lt_of_le zero_lt_one (one_le_kHerm ℓ)

lemma kHerm_sq (ℓ : ℕ) : (kHerm ℓ) ^ 2 = 2 * (ℓ : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

lemma tendsto_kHerm : Tendsto kHerm atTop atTop := by
  have h1 : Tendsto (fun ℓ : ℕ => 2 * (ℓ : ℝ) + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  exact (Real.tendsto_sqrt_atTop).comp h1

/-- Normalization radius `R_ℓ = √(H_ℓ(0)² + (H_ℓ'(0) / k_ℓ)²) > 0`. -/
def RHerm (ℓ : ℕ) : ℝ :=
  Real.sqrt (((physicistsHermite ℓ).eval 0) ^ 2 +
    ((physicistsHermite ℓ).derivative.eval 0 / kHerm ℓ) ^ 2)

lemma physicistsHermite_eval_zero_or_deriv_ne_zero (ℓ : ℕ) :
    (physicistsHermite ℓ).eval 0 ≠ 0 ∨ (physicistsHermite ℓ).derivative.eval 0 ≠ 0 := by
  induction ℓ using Nat.twoStepInduction with
  | zero => left; simp [physicistsHermite]
  | one => right; simp [physicistsHermite]
  | more n ih0 ih1 =>
    have hstep : physicistsHermite (n + 2) =
        2 * Polynomial.X * physicistsHermite (n + 1) -
          Polynomial.C (2 * ((n + 1 : ℕ) : ℝ)) * physicistsHermite n := rfl
    have hev0 : (physicistsHermite (n + 2)).eval 0 =
        -(2 * ((n + 1 : ℕ) : ℝ)) * (physicistsHermite n).eval 0 := by
      rw [hstep]; simp
    have hder0 : (physicistsHermite (n + 2)).derivative.eval 0 =
        (2 * ((n + 2 : ℕ) : ℝ)) * (physicistsHermite (n + 1)).eval 0 := by
      rw [physicistsHermite_derivative (n + 1)]
      simp only [eval_mul, eval_C, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    rcases ih0 with h0 | hd0
    · left
      rw [hev0]
      exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) h0
    · rcases ih1 with h1 | hd1
      · right
        rw [hder0]
        exact mul_ne_zero (by positivity) h1
      · -- Also impossible since H_{n+1}' = 2(n+1) H_n, so H_{n+1}'(0) ≠ 0 ⇒ H_n(0) ≠ 0!
        left
        rw [physicistsHermite_derivative n] at hd1
        simp only [eval_mul, eval_C] at hd1
        have hn0 : (physicistsHermite n).eval 0 ≠ 0 := right_ne_zero_of_mul hd1
        rw [hev0]
        exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hn0

lemma RHerm_pos (ℓ : ℕ) : 0 < RHerm ℓ := by
  unfold RHerm
  apply Real.sqrt_pos.mpr
  rcases physicistsHermite_eval_zero_or_deriv_ne_zero ℓ with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (div_ne_zero h (kHerm_pos ℓ).ne'))

/-- Normalized real Hermite polynomial `φ_ℓ(X) = H_ℓ(X) / R_ℓ`. -/
def phiHerm (ℓ : ℕ) : Polynomial ℝ :=
  Polynomial.C (RHerm ℓ)⁻¹ * physicistsHermite ℓ

/-- Complexified `φ_ℓ`. -/
def phiHermC (ℓ : ℕ) : Polynomial ℂ :=
  (phiHerm ℓ).map (algebraMap ℝ ℂ)

lemma phiHerm_ode (ℓ : ℕ) :
    (phiHerm ℓ).derivative.derivative + (-2 * Polynomial.X) * (phiHerm ℓ).derivative =
      -(Polynomial.C (2 * (ℓ : ℝ)) * phiHerm ℓ) := by
  unfold phiHerm
  simp only [derivative_C_mul]
  have h := congrArg (fun p => Polynomial.C (RHerm ℓ)⁻¹ * p) (physicistsHermite_ode ℓ)
  linear_combination h

lemma phiHerm_degree (ℓ : ℕ) : (phiHerm ℓ).degree = (ℓ : WithBot ℕ) := by
  unfold phiHerm
  rw [Polynomial.degree_C_mul (inv_ne_zero (RHerm_pos ℓ).ne'), physicistsHermite_degree]

/-- Oscillator eigenfunction `ỹ_ℓ(z) = e^{-z²/2} φ_ℓ(z)`. -/
def yTilde (ℓ : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / 2) * (phiHermC ℓ).eval z

lemma hasDerivAt_yTilde (ℓ : ℕ) (z : ℂ) :
    HasDerivAt (yTilde ℓ)
      (Complex.exp (-(z ^ 2) / 2) * ((phiHermC ℓ).derivative.eval z - z * (phiHermC ℓ).eval z)) z := by
  unfold yTilde
  have h1 : HasDerivAt (fun w : ℂ => -(w ^ 2) / 2) (-z) z := by
    have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have := (hsq.neg).div_const 2
    convert this using 1; ring
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-(w ^ 2) / 2))
      (Complex.exp (-(z ^ 2) / 2) * (-z)) z := h1.cexp
  have hpoly : HasDerivAt (fun w : ℂ => (phiHermC ℓ).eval w) ((phiHermC ℓ).derivative.eval z) z :=
    Polynomial.hasDerivAt (phiHermC ℓ) z
  convert hexp.mul hpoly using 1
  ring

lemma hasDerivAt_yTilde_deriv (ℓ : ℕ) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (-(w ^ 2) / 2) *
        ((phiHermC ℓ).derivative.eval w - w * (phiHermC ℓ).eval w))
      ((z ^ 2 - (kHerm ℓ : ℂ) ^ 2) * yTilde ℓ z) z := by
  have h1 : HasDerivAt (fun w : ℂ => -(w ^ 2) / 2) (-z) z := by
    have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    convert (hsq.neg).div_const 2 using 1; ring
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-(w ^ 2) / 2))
      (Complex.exp (-(z ^ 2) / 2) * (-z)) z := h1.cexp
  have hp1 : HasDerivAt (fun w : ℂ => (phiHermC ℓ).derivative.eval w)
      ((phiHermC ℓ).derivative.derivative.eval z) z :=
    Polynomial.hasDerivAt (phiHermC ℓ).derivative z
  have hp0 : HasDerivAt (fun w : ℂ => (phiHermC ℓ).eval w) ((phiHermC ℓ).derivative.eval z) z :=
    Polynomial.hasDerivAt (phiHermC ℓ) z
  have hlin : HasDerivAt (fun w : ℂ => (phiHermC ℓ).derivative.eval w - w * (phiHermC ℓ).eval w)
      ((phiHermC ℓ).derivative.derivative.eval z -
        (1 * (phiHermC ℓ).eval z + z * (phiHermC ℓ).derivative.eval z)) z :=
    hp1.sub ((hasDerivAt_id z).mul hp0)
  convert hexp.mul hlin using 1
  -- Use phiHerm_ode mapped to ℂ and evaluated at z
  have hode_C := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (phiHerm_ode ℓ)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_ofNat,
    Polynomial.map_X, Polynomial.map_C] at hode_C
  have hode_eval := congrArg (Polynomial.eval z) hode_C
  simp only [eval_add, eval_mul, eval_neg, eval_ofNat, eval_X, eval_C] at hode_eval
  have hk2 : ((kHerm ℓ : ℂ) ^ 2) = 2 * (ℓ : ℂ) + 1 := by
    exact_mod_cast kHerm_sq ℓ
  rw [hk2]
  dsimp only [yTilde, phiHermC] at hode_eval ⊢
  have hcoef : (algebraMap ℝ ℂ) (2 * (ℓ : ℝ)) = 2 * (ℓ : ℂ) := by simp
  rw [hcoef] at hode_eval
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map] at hode_eval
  linear_combination -Complex.exp (-(z ^ 2) / 2) * hode_eval

lemma norm_cos_le_exp_abs_im (ζ : ℂ) : ‖Complex.cos ζ‖ ≤ Real.exp |ζ.im| := by
  rw [Complex.cos]
  calc _ ≤ (‖Complex.exp (ζ * Complex.I)‖ + ‖Complex.exp (-ζ * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = (Real.exp (-ζ.im) + Real.exp ζ.im) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
    _ ≤ (Real.exp |ζ.im| + Real.exp |ζ.im|) / 2 := by
        have h1 : Real.exp (-ζ.im) ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (neg_le_abs _)
        have h2 : Real.exp ζ.im ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (le_abs_self _)
        linarith
    _ = Real.exp |ζ.im| := by ring

lemma norm_sin_le_exp_abs_im (ζ : ℂ) : ‖Complex.sin ζ‖ ≤ Real.exp |ζ.im| := by
  rw [Complex.sin]
  calc _ ≤ (‖Complex.exp (-ζ * Complex.I)‖ + ‖Complex.exp (ζ * Complex.I)‖) / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ = (Real.exp ζ.im + Real.exp (-ζ.im)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp]
        simp
    _ ≤ (Real.exp |ζ.im| + Real.exp |ζ.im|) / 2 := by
        have h1 : Real.exp ζ.im ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (le_abs_self _)
        have h2 : Real.exp (-ζ.im) ≤ Real.exp |ζ.im| := Real.exp_le_exp.mpr (neg_le_abs _)
        linarith
    _ = Real.exp |ζ.im| := by ring

/-- Exact Volterra integral equation (3.3) for `ỹ_ℓ`. -/
theorem yTilde_volterra (ℓ : ℕ) (z : ℂ) :
    let U : ℝ := (phiHerm ℓ).eval 0
    let V : ℝ := (phiHerm ℓ).derivative.eval 0 / kHerm ℓ
    yTilde ℓ z = (U : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
      (V : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z) +
      ((kHerm ℓ : ℂ)⁻¹) *
        ∫ τ in (0 : ℝ)..1,
          z * Complex.sin ((kHerm ℓ : ℂ) * ((1 - (τ : ℂ)) * z)) *
            (((τ : ℂ) * z) ^ 2) * yTilde ℓ ((τ : ℂ) * z) := by
  intro U V
  let k : ℂ := (kHerm ℓ : ℂ)
  have hk_ne : k ≠ 0 := Complex.ofReal_ne_zero.mpr (kHerm_pos ℓ).ne'
  let dy : ℂ → ℂ := fun w => Complex.exp (-(w ^ 2) / 2) *
    ((phiHermC ℓ).derivative.eval w - w * (phiHermC ℓ).eval w)
  let Φ : ℝ → ℂ := fun τ =>
    Complex.sin (k * ((1 - (τ : ℂ)) * z)) * dy ((τ : ℂ) * z) +
    k * Complex.cos (k * ((1 - (τ : ℂ)) * z)) * yTilde ℓ ((τ : ℂ) * z)
  have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ
      (z * Complex.sin (k * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) * yTilde ℓ ((τ : ℂ) * z)) τ := by
    intro τ
    have hτ : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const z
    have harg : HasDerivAt (fun t : ℝ => k * ((1 - (t : ℂ)) * z)) (-(k * z)) τ := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (0 - 1) τ :=
        (hasDerivAt_const τ (1 : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := τ))
      have h2 := (h1.mul_const z).const_mul k
      convert h2 using 1; ring
    have hsin : HasDerivAt (fun t : ℝ => Complex.sin (k * ((1 - (t : ℂ)) * z)))
        (Complex.cos (k * ((1 - (τ : ℂ)) * z)) * (-(k * z))) τ := by
      have h := (Complex.hasDerivAt_sin (k * ((1 - (τ : ℂ)) * z))).scomp τ harg
      rw [smul_eq_mul, mul_comm] at h
      exact h
    have hcos : HasDerivAt (fun t : ℝ => Complex.cos (k * ((1 - (t : ℂ)) * z)))
        (-Complex.sin (k * ((1 - (τ : ℂ)) * z)) * (-(k * z))) τ := by
      have h := (Complex.hasDerivAt_cos (k * ((1 - (τ : ℂ)) * z))).scomp τ harg
      rw [smul_eq_mul, mul_comm] at h
      exact h
    have hy : HasDerivAt (fun t : ℝ => yTilde ℓ ((t : ℂ) * z)) (z * dy ((τ : ℂ) * z)) τ := by
      have h := (hasDerivAt_yTilde ℓ ((τ : ℂ) * z)).scomp τ hτ
      exact h
    have hdy : HasDerivAt (fun t : ℝ => dy ((t : ℂ) * z))
        (z * ((((τ : ℂ) * z) ^ 2 - k ^ 2) * yTilde ℓ ((τ : ℂ) * z))) τ := by
      have h := (hasDerivAt_yTilde_deriv ℓ ((τ : ℂ) * z)).scomp τ hτ
      exact h
    have htot := (hsin.mul hdy).add ((hcos.const_mul k).mul hy)
    convert htot using 1
    ring
  have hcont_y : Continuous (fun τ : ℝ => yTilde ℓ ((τ : ℂ) * z)) := by
    unfold yTilde
    have h1 : Continuous (fun τ : ℝ => Complex.exp (-(((τ : ℂ) * z) ^ 2) / 2)) := by fun_prop
    have h2 : Continuous (fun τ : ℝ => (phiHermC ℓ).eval ((τ : ℂ) * z)) :=
      (Polynomial.continuous (phiHermC ℓ)).comp (by fun_prop)
    exact h1.mul h2
  have hcont : Continuous (fun τ : ℝ =>
      z * Complex.sin (k * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) * yTilde ℓ ((τ : ℂ) * z)) := by
    have h1 : Continuous (fun τ : ℝ => z * Complex.sin (k * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2)) := by
      fun_prop
    exact h1.mul hcont_y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => hΦ_deriv τ) (hcont.intervalIntegrable 0 1)
  have hΦ1 : Φ 1 = k * yTilde ℓ z := by simp [Φ]
  have hΦ0 : Φ 0 = Complex.sin (k * z) * (k * (V : ℂ)) + k * Complex.cos (k * z) * (U : ℂ) := by
    simp only [Φ, dy, yTilde, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, neg_zero, zero_div,
      Complex.exp_zero, zero_pow two_ne_zero]
    have hU : (phiHermC ℓ).eval 0 = (U : ℂ) := by
      dsimp only [U, phiHermC]
      rw [Polynomial.eval_map, ← map_zero (algebraMap ℝ ℂ), Polynomial.eval₂_at_apply]
      rfl
    have hV : (phiHermC ℓ).derivative.eval 0 = k * (V : ℂ) := by
      dsimp only [V, k, phiHermC]
      rw [Polynomial.derivative_map, Polynomial.eval_map,
        ← map_zero (algebraMap ℝ ℂ), Polynomial.eval₂_at_apply]
      change (((phiHerm ℓ).derivative.eval 0 : ℝ) : ℂ) =
        (kHerm ℓ : ℂ) * (((phiHerm ℓ).derivative.eval 0 / kHerm ℓ : ℝ) : ℂ)
      rw [Complex.ofReal_div, mul_div_cancel₀ _ hk_ne]
    rw [hU, hV]
  rw [hΦ1, hΦ0] at hftc
  have hsol : k * yTilde ℓ z =
      k * ((U : ℂ) * Complex.cos (k * z) + (V : ℂ) * Complex.sin (k * z)) +
        ∫ τ in (0 : ℝ)..1,
          z * Complex.sin (k * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) * yTilde ℓ ((τ : ℂ) * z) := by
    calc k * yTilde ℓ z
        = (Complex.sin (k * z) * (k * (V : ℂ)) + k * Complex.cos (k * z) * (U : ℂ)) +
            (k * yTilde ℓ z - (Complex.sin (k * z) * (k * (V : ℂ)) + k * Complex.cos (k * z) * (U : ℂ))) := by ring
      _ = k * ((U : ℂ) * Complex.cos (k * z) + (V : ℂ) * Complex.sin (k * z)) +
            ∫ τ in (0 : ℝ)..1,
              z * Complex.sin (k * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) * yTilde ℓ ((τ : ℂ) * z) := by
          rw [← hftc]; ring
  have hdiv := congrArg (fun w : ℂ => k⁻¹ * w) hsol
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne,
    one_mul] at hdiv
  exact hdiv

/-- **Lemma 3.1 (Normalized Hermite oscillator estimates).**
On every disk `‖z‖ ≤ ρ` (`ρ > 0`), `φ_ℓ(z) = e^{z²/2} (U_ℓ cos(k_ℓ z) + V_ℓ sin(k_ℓ z) + E_ℓ(z))`
with `U_ℓ² + V_ℓ² = 1` and `‖E_ℓ(z)‖ ≤ (C_ρ / k_ℓ) e^{k_ℓ |Im z|}` where `C_ρ = √2 ρ³ e^{ρ³}`. -/
theorem lem_3_1_hermite_osc_asymp (ℓ : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    let U : ℝ := (phiHerm ℓ).eval 0
    let V : ℝ := (phiHerm ℓ).derivative.eval 0 / kHerm ℓ
    U ^ 2 + V ^ 2 = 1 ∧
    ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖yTilde ℓ z - ((U : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
          (V : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z))‖ ≤
        (Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3) / kHerm ℓ) * Real.exp (kHerm ℓ * |z.im|) := by
  intro U V
  have hUV : U ^ 2 + V ^ 2 = 1 := by
    dsimp only [U, V, phiHerm]
    simp only [eval_mul, eval_C, derivative_C_mul]
    have hR : 0 < RHerm ℓ := RHerm_pos ℓ
    have hR2 : (RHerm ℓ) ^ 2 = ((physicistsHermite ℓ).eval 0) ^ 2 +
        ((physicistsHermite ℓ).derivative.eval 0 / kHerm ℓ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hRne : RHerm ℓ ≠ 0 := hR.ne'
    calc ((RHerm ℓ)⁻¹ * (physicistsHermite ℓ).eval 0) ^ 2 +
          ((RHerm ℓ)⁻¹ * (physicistsHermite ℓ).derivative.eval 0 / kHerm ℓ) ^ 2
        = ((RHerm ℓ) ^ 2)⁻¹ * (((physicistsHermite ℓ).eval 0) ^ 2 +
            ((physicistsHermite ℓ).derivative.eval 0 / kHerm ℓ) ^ 2) := by ring
      _ = ((RHerm ℓ) ^ 2)⁻¹ * (RHerm ℓ) ^ 2 := by rw [hR2]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hRne)
  refine ⟨hUV, fun z hz => ?_⟩
  have hUV_sum : |U| + |V| ≤ Real.sqrt 2 := by
    have hsq : (|U| + |V|) ^ 2 ≤ 2 := by
      have : (|U| - |V|) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : |U| ^ 2 = U ^ 2 := sq_abs U
      have h2 : |V| ^ 2 = V ^ 2 := sq_abs V
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  -- Define W(τ) = exp(-k_ℓ * τ * |z.im|) * ‖yTilde ℓ (τ * z)‖ for τ ∈ [0, 1]
  let k : ℝ := kHerm ℓ
  have hk1 : 1 ≤ k := one_le_kHerm ℓ
  have hkpos : 0 < k := kHerm_pos ℓ
  let W : ℝ → ℝ := fun τ => Real.exp (-(k * τ * |z.im|)) * ‖yTilde ℓ ((τ : ℂ) * z)‖
  have hW_cont : Continuous W := by
    unfold W yTilde
    have h1 : Continuous (fun τ : ℝ => Real.exp (-(k * τ * |z.im|))) := by fun_prop
    have h2 : Continuous (fun τ : ℝ => Complex.exp (-(((τ : ℂ) * z) ^ 2) / 2)) := by fun_prop
    have h3 : Continuous (fun τ : ℝ => (phiHermC ℓ).eval ((τ : ℂ) * z)) :=
      (Polynomial.continuous (phiHermC ℓ)).comp (by fun_prop)
    exact h1.mul (h2.mul h3).norm
  have hW_nonneg : ∀ τ, 0 ≤ W τ := fun τ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  -- Step 1: Integral inequality W(τ) ≤ √2 + (ρ³ / k) ∫_0^τ W(σ) dσ for τ ∈ [0, 1]
  have hW_ineq : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      W τ ≤ Real.sqrt 2 + (ρ ^ 3 / k) * ∫ σ in (0 : ℝ)..τ, W σ := by
    intro τ hτ
    -- Apply yTilde_volterra at w = τ * z
    have hvol := yTilde_volterra ℓ ((τ : ℂ) * z)
    dsimp only at hvol
    have him_τz : |((τ : ℂ) * z).im| = τ * |z.im| := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        abs_mul, abs_of_nonneg hτ.1]
    have hmain_bd : ‖(U : ℂ) * Complex.cos ((k : ℂ) * ((τ : ℂ) * z)) +
        (V : ℂ) * Complex.sin ((k : ℂ) * ((τ : ℂ) * z))‖ ≤
        Real.sqrt 2 * Real.exp (k * τ * |z.im|) := by
      have him_arg : |((k : ℂ) * ((τ : ℂ) * z)).im| = k * τ * |z.im| := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos hkpos, him_τz, mul_assoc]
      calc _ ≤ ‖(U : ℂ) * Complex.cos ((k : ℂ) * ((τ : ℂ) * z))‖ +
            ‖(V : ℂ) * Complex.sin ((k : ℂ) * ((τ : ℂ) * z))‖ := norm_add_le _ _
        _ = |U| * ‖Complex.cos ((k : ℂ) * ((τ : ℂ) * z))‖ +
            |V| * ‖Complex.sin ((k : ℂ) * ((τ : ℂ) * z))‖ := by
              simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |U| * Real.exp (k * τ * |z.im|) + |V| * Real.exp (k * τ * |z.im|) := by
              have hc := norm_cos_le_exp_abs_im ((k : ℂ) * ((τ : ℂ) * z))
              have hs := norm_sin_le_exp_abs_im ((k : ℂ) * ((τ : ℂ) * z))
              rw [him_arg] at hc hs
              gcongr
        _ = (|U| + |V|) * Real.exp (k * τ * |z.im|) := by ring
        _ ≤ Real.sqrt 2 * Real.exp (k * τ * |z.im|) :=
              mul_le_mul_of_nonneg_right hUV_sum (Real.exp_pos _).le
    -- Bound the integral term in yTilde_volterra at τ * z, changing variable σ = s * τ!
    have hint_bd : ‖((k : ℂ)⁻¹) * ∫ s in (0 : ℝ)..1,
        ((τ : ℂ) * z) * Complex.sin ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z))) *
          (((s : ℂ) * ((τ : ℂ) * z)) ^ 2) * yTilde ℓ ((s : ℂ) * ((τ : ℂ) * z))‖ ≤
        (ρ ^ 3 / k) * Real.exp (k * τ * |z.im|) * ∫ σ in (0 : ℝ)..τ, W σ := by
      by_cases hτ0 : τ = 0
      · subst hτ0; simp
      · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos]
        -- Pointwise norm bound on integrand for s ∈ [0, 1]
        have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖((τ : ℂ) * z) * Complex.sin ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z))) *
              (((s : ℂ) * ((τ : ℂ) * z)) ^ 2) * yTilde ℓ ((s : ℂ) * ((τ : ℂ) * z))‖ ≤
            (ρ ^ 3 * Real.exp (k * τ * |z.im|)) * (τ * W (s * τ)) := by
          intro s hs
          have hnorm_τz : ‖(τ : ℂ) * z‖ ≤ τ * ρ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτpos]
            exact mul_le_mul_of_nonneg_left hz hτpos.le
          have hnorm_sτz : ‖(s : ℂ) * ((τ : ℂ) * z)‖ ≤ ρ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
            calc s * ‖(τ : ℂ) * z‖ ≤ 1 * (τ * ρ) :=
                  mul_le_mul hs.2 hnorm_τz (norm_nonneg _) zero_le_one
              _ ≤ 1 * (1 * ρ) := by nlinarith [hτ.2]
              _ = ρ := by ring
          have hsin_bd : ‖Complex.sin ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z)))‖ ≤
              Real.exp (k * (1 - s) * τ * |z.im|) := by
            have h := norm_sin_le_exp_abs_im ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z)))
            have him_eq : |((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z))).im| =
                k * (1 - s) * τ * |z.im| := by
              have hcast : (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) := by simp
              have hnonneg : 0 ≤ k * (1 - s) * τ :=
                mul_nonneg (mul_nonneg hkpos.le (sub_nonneg.mpr hs.2)) hτpos.le
              rw [hcast, ← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                abs_mul, abs_of_nonneg hnonneg]
            rwa [him_eq] at h
          have hW_eq : ‖yTilde ℓ ((s : ℂ) * ((τ : ℂ) * z))‖ =
              Real.exp (k * (s * τ) * |z.im|) * W (s * τ) := by
            dsimp only [W]
            rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add]
            simp
          rw [norm_mul, norm_mul, norm_mul, norm_pow, hW_eq]
          have hexp_comb : Real.exp (k * (1 - s) * τ * |z.im|) * Real.exp (k * (s * τ) * |z.im|) =
              Real.exp (k * τ * |z.im|) := by
            rw [← Real.exp_add]; congr 1; ring
          calc ‖(τ : ℂ) * z‖ * ‖Complex.sin ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z)))‖ *
                ‖(s : ℂ) * ((τ : ℂ) * z)‖ ^ 2 * (Real.exp (k * (s * τ) * |z.im|) * W (s * τ))
              ≤ (τ * ρ) * Real.exp (k * (1 - s) * τ * |z.im|) * ρ ^ 2 *
                  (Real.exp (k * (s * τ) * |z.im|) * W (s * τ)) := by
                have hsq_le : ‖(s : ℂ) * ((τ : ℂ) * z)‖ ^ 2 ≤ ρ ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hnorm_sτz 2
                have hW0 : 0 ≤ Real.exp (k * (s * τ) * |z.im|) * W (s * τ) :=
                  mul_nonneg (Real.exp_pos _).le (hW_nonneg _)
                gcongr
            _ = (ρ ^ 3 * (Real.exp (k * (1 - s) * τ * |z.im|) * Real.exp (k * (s * τ) * |z.im|))) *
                  (τ * W (s * τ)) := by ring
            _ = (ρ ^ 3 * Real.exp (k * τ * |z.im|)) * (τ * W (s * τ)) := by rw [hexp_comb]
        have hint_le : ‖∫ s in (0 : ℝ)..1,
            ((τ : ℂ) * z) * Complex.sin ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z))) *
              (((s : ℂ) * ((τ : ℂ) * z)) ^ 2) * yTilde ℓ ((s : ℂ) * ((τ : ℂ) * z))‖ ≤
            ∫ s in (0 : ℝ)..1, (ρ ^ 3 * Real.exp (k * τ * |z.im|)) * (τ * W (s * τ)) := by
          refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
          apply intervalIntegral.integral_mono_on zero_le_one
          · have hc1 : Continuous (fun s : ℝ =>
                ((τ : ℂ) * z) * Complex.sin ((k : ℂ) * ((1 - (s : ℂ)) * ((τ : ℂ) * z))) *
                  (((s : ℂ) * ((τ : ℂ) * z)) ^ 2)) := by fun_prop
            have hc2 : Continuous (fun s : ℝ => yTilde ℓ ((s : ℂ) * ((τ : ℂ) * z))) := by
              unfold yTilde
              exact Continuous.mul (by fun_prop) ((Polynomial.continuous (phiHermC ℓ)).comp (by fun_prop))
            exact (hc1.mul hc2).norm.intervalIntegrable 0 1
          · exact Continuous.intervalIntegrable (by fun_prop) 0 1
          · exact hpt
        have hchg : (∫ s in (0 : ℝ)..1, τ * W (s * τ)) = ∫ σ in (0 : ℝ)..τ, W σ := by
          have h := intervalIntegral.integral_comp_mul_right (f := W) (a := (0 : ℝ)) (b := 1) hτpos.ne'
          simp only [zero_mul, one_mul, smul_eq_mul] at h
          rw [intervalIntegral.integral_const_mul, h]
          field_simp [hτpos.ne']
        rw [intervalIntegral.integral_const_mul, hchg] at hint_le
        calc k⁻¹ * ‖∫ s in (0 : ℝ)..1, _‖
            ≤ k⁻¹ * ((ρ ^ 3 * Real.exp (k * τ * |z.im|)) * ∫ σ in (0 : ℝ)..τ, W σ) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hkpos.le)
          _ = (ρ ^ 3 / k) * Real.exp (k * τ * |z.im|) * ∫ σ in (0 : ℝ)..τ, W σ := by ring
    -- Multiply ‖yTilde ℓ (τ * z)‖ by exp(-k τ |z.im|)
    have hnorm_y : ‖yTilde ℓ ((τ : ℂ) * z)‖ ≤
        Real.exp (k * τ * |z.im|) * (Real.sqrt 2 + (ρ ^ 3 / k) * ∫ σ in (0 : ℝ)..τ, W σ) := by
      rw [hvol]
      calc _ ≤ ‖(U : ℂ) * Complex.cos ((k : ℂ) * ((τ : ℂ) * z)) +
              (V : ℂ) * Complex.sin ((k : ℂ) * ((τ : ℂ) * z))‖ +
            ‖((k : ℂ)⁻¹) * ∫ s in (0 : ℝ)..1, _‖ := norm_add_le _ _
        _ ≤ Real.sqrt 2 * Real.exp (k * τ * |z.im|) +
            (ρ ^ 3 / k) * Real.exp (k * τ * |z.im|) * ∫ σ in (0 : ℝ)..τ, W σ :=
            add_le_add hmain_bd hint_bd
        _ = _ := by ring
    dsimp only [W]
    calc Real.exp (-(k * τ * |z.im|)) * ‖yTilde ℓ ((τ : ℂ) * z)‖
        ≤ Real.exp (-(k * τ * |z.im|)) *
            (Real.exp (k * τ * |z.im|) * (Real.sqrt 2 + (ρ ^ 3 / k) * ∫ σ in (0 : ℝ)..τ, W σ)) :=
          mul_le_mul_of_nonneg_left hnorm_y (Real.exp_pos _).le
      _ = Real.sqrt 2 + (ρ ^ 3 / k) * ∫ σ in (0 : ℝ)..τ, W σ := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  -- Step 2: Elementary Grönwall bound: W(τ) ≤ √2 * exp(ρ³) for all τ ∈ [0, 1]
  let α : ℝ := ρ ^ 3 / k
  have hα_pos : 0 < α := div_pos (pow_pos hρ 3) hkpos
  let F : ℝ → ℝ := fun τ => ∫ σ in (0 : ℝ)..τ, W σ
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (W τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hW_cont.intervalIntegrable 0 τ)
      (hW_cont.stronglyMeasurableAtFilter _ _) hW_cont.continuousAt
  let G : ℝ → ℝ := fun τ => Real.exp (-(α * τ)) * F τ + (Real.sqrt 2 / α) * Real.exp (-(α * τ))
  have hG_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G (Real.exp (-(α * τ)) * (W τ - (Real.sqrt 2 + α * F τ))) τ := by
    intro τ _
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(α * t))) (Real.exp (-(α * τ)) * (-α)) τ := by
      have h1 : HasDerivAt (fun t : ℝ => -(α * t)) (-(α * 1)) τ :=
        ((hasDerivAt_id τ).const_mul α).neg
      rw [mul_one] at h1
      exact h1.exp
    have htot := (hexp.mul (hF_deriv τ)).add (hexp.const_mul (Real.sqrt 2 / α))
    convert htot using 1
    field_simp [hα_pos.ne']
    ring
  have hG_anti : AntitoneOn G (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun τ hτ => (hG_deriv τ hτ).continuousAt.continuousWithinAt
    · exact fun τ hτ => (hG_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      have hτI : τ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hτ
      rw [(hG_deriv τ hτI).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hW_ineq τ hτI])
  have hW_gronwall : ∀ τ ∈ Set.Icc (0 : ℝ) 1, W τ ≤ Real.sqrt 2 * Real.exp (ρ ^ 3) := by
    intro τ hτ
    have hG_le : G τ ≤ G 0 := hG_anti (by norm_num) hτ hτ.1
    have hG0 : G 0 = Real.sqrt 2 / α := by simp [G, F]
    rw [hG0] at hG_le
    have hF_bd : α * F τ + Real.sqrt 2 ≤ Real.sqrt 2 * Real.exp (α * τ) := by
      have h1 : Real.exp (-(α * τ)) * (F τ + Real.sqrt 2 / α) ≤ Real.sqrt 2 / α := by
        dsimp only [G] at hG_le; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (α * τ)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hα_pos.le
      have h4 : α * (F τ + Real.sqrt 2 / α) = α * F τ + Real.sqrt 2 := by
        field_simp [hα_pos.ne']
      have h5 : α * (Real.exp (α * τ) * (Real.sqrt 2 / α)) = Real.sqrt 2 * Real.exp (α * τ) := by
        field_simp [hα_pos.ne']
      linarith
    have hα_le : α * τ ≤ ρ ^ 3 := by
      dsimp only [α]
      calc (ρ ^ 3 / k) * τ ≤ (ρ ^ 3 / 1) * 1 := by
            have hdiv : ρ ^ 3 / k ≤ ρ ^ 3 / 1 :=
              div_le_div_of_nonneg_left (pow_pos hρ 3).le zero_lt_one hk1
            exact mul_le_mul hdiv hτ.2 hτ.1 (by positivity)
        _ = ρ ^ 3 := by ring
    calc W τ ≤ Real.sqrt 2 + α * F τ := hW_ineq τ hτ
      _ ≤ Real.sqrt 2 * Real.exp (α * τ) := by linarith
      _ ≤ Real.sqrt 2 * Real.exp (ρ ^ 3) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hα_le) (Real.sqrt_nonneg 2)
  -- Step 3: Substitute hW_gronwall back into yTilde_volterra at z!
  have hvol1 := yTilde_volterra ℓ z
  dsimp only at hvol1
  rw [show yTilde ℓ z - ((U : ℂ) * Complex.cos ((k : ℂ) * z) + (V : ℂ) * Complex.sin ((k : ℂ) * z)) =
      ((k : ℂ)⁻¹) * ∫ τ in (0 : ℝ)..1,
        z * Complex.sin ((k : ℂ) * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) *
          yTilde ℓ ((τ : ℂ) * z) by linear_combination hvol1]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos]
  have hint_pt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖z * Complex.sin ((k : ℂ) * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) *
        yTilde ℓ ((τ : ℂ) * z)‖ ≤
      (Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)) * Real.exp (k * |z.im|) := by
    intro τ hτ
    have hsin : ‖Complex.sin ((k : ℂ) * ((1 - (τ : ℂ)) * z))‖ ≤ Real.exp (k * (1 - τ) * |z.im|) := by
      have h := norm_sin_le_exp_abs_im ((k : ℂ) * ((1 - (τ : ℂ)) * z))
      have him : |((k : ℂ) * ((1 - (τ : ℂ)) * z)).im| = k * (1 - τ) * |z.im| := by
        have hcast : (1 - (τ : ℂ)) = ((1 - τ : ℝ) : ℂ) := by simp
        rw [hcast, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg (by nlinarith [hkpos, hτ.2])]
      rwa [him] at h
    have hy : ‖yTilde ℓ ((τ : ℂ) * z)‖ ≤ Real.sqrt 2 * Real.exp (ρ ^ 3) * Real.exp (k * τ * |z.im|) := by
      have hW_eq : ‖yTilde ℓ ((τ : ℂ) * z)‖ = Real.exp (k * τ * |z.im|) * W τ := by
        dsimp only [W]; rw [← mul_assoc, ← Real.exp_add]; simp
      rw [hW_eq]
      calc Real.exp (k * τ * |z.im|) * W τ
          ≤ Real.exp (k * τ * |z.im|) * (Real.sqrt 2 * Real.exp (ρ ^ 3)) :=
            mul_le_mul_of_nonneg_left (hW_gronwall τ hτ) (Real.exp_pos _).le
        _ = Real.sqrt 2 * Real.exp (ρ ^ 3) * Real.exp (k * τ * |z.im|) := by ring
    have hτz : ‖(τ : ℂ) * z‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact (mul_le_mul hτ.2 hz (norm_nonneg _) zero_le_one).trans_eq (one_mul ρ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hexp_comb : Real.exp (k * (1 - τ) * |z.im|) * Real.exp (k * τ * |z.im|) =
        Real.exp (k * |z.im|) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖z‖ * ‖Complex.sin ((k : ℂ) * ((1 - (τ : ℂ)) * z))‖ * ‖(τ : ℂ) * z‖ ^ 2 *
          ‖yTilde ℓ ((τ : ℂ) * z)‖
        ≤ ρ * Real.exp (k * (1 - τ) * |z.im|) * ρ ^ 2 *
            (Real.sqrt 2 * Real.exp (ρ ^ 3) * Real.exp (k * τ * |z.im|)) := by
          have hsq : ‖(τ : ℂ) * z‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτz 2
          gcongr
      _ = (Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)) *
            (Real.exp (k * (1 - τ) * |z.im|) * Real.exp (k * τ * |z.im|)) := by ring
      _ = (Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)) * Real.exp (k * |z.im|) := by rw [hexp_comb]
  have hint_tot : ‖∫ τ in (0 : ℝ)..1,
      z * Complex.sin ((k : ℂ) * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2) *
        yTilde ℓ ((τ : ℂ) * z)‖ ≤
      (Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)) * Real.exp (k * |z.im|) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (by
        have hc1 : Continuous (fun τ : ℝ => z * Complex.sin ((k : ℂ) * ((1 - (τ : ℂ)) * z)) * (((τ : ℂ) * z) ^ 2)) := by
          fun_prop
        have hc2 : Continuous (fun τ : ℝ => yTilde ℓ ((τ : ℂ) * z)) := by
          unfold yTilde
          exact Continuous.mul (by fun_prop) ((Polynomial.continuous (phiHermC ℓ)).comp (by fun_prop))
        exact (hc1.mul hc2).norm.intervalIntegrable 0 1)
      intervalIntegrable_const hint_pt
    simpa using hle
  calc k⁻¹ * ‖∫ τ in (0 : ℝ)..1, _‖
      ≤ k⁻¹ * ((Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)) * Real.exp (k * |z.im|)) :=
        mul_le_mul_of_nonneg_left hint_tot (inv_nonneg.mpr hkpos.le)
    _ = (Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3) / k) * Real.exp (k * |z.im|) := by ring

/-- **Lemma 3.1(i):** On every compact disk `‖z‖ ≤ ρ`, `‖φ_ℓ(z)‖ ≤ C_ρ e^{k_ℓ |Im z|}`. -/
theorem lem_3_1_upper {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) (z : ℂ), ‖z‖ ≤ ρ →
      ‖(phiHermC ℓ).eval z‖ ≤ C * Real.exp (kHerm ℓ * |z.im|) := by
  let C₀ : ℝ := Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)
  let C : ℝ := Real.exp (ρ ^ 2 / 2) * (Real.sqrt 2 + C₀)
  refine ⟨C, by positivity, fun ℓ z hz => ?_⟩
  obtain ⟨hUV, hasymp⟩ := lem_3_1_hermite_osc_asymp ℓ hρ
  have hUV_sum : |(phiHerm ℓ).eval 0| + |(phiHerm ℓ).derivative.eval 0 / kHerm ℓ| ≤ Real.sqrt 2 := by
    have : (|(phiHerm ℓ).eval 0| - |(phiHerm ℓ).derivative.eval 0 / kHerm ℓ|) ^ 2 ≥ 0 := sq_nonneg _
    have h1 := sq_abs ((phiHerm ℓ).eval 0)
    have h2 := sq_abs ((phiHerm ℓ).derivative.eval 0 / kHerm ℓ)
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hphi_eq : (phiHermC ℓ).eval z = Complex.exp (z ^ 2 / 2) * yTilde ℓ z := by
    unfold yTilde
    rw [← mul_assoc, ← Complex.exp_add]
    have : z ^ 2 / 2 + -(z ^ 2) / 2 = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have hexp_bd : ‖Complex.exp (z ^ 2 / 2)‖ ≤ Real.exp (ρ ^ 2 / 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (z ^ 2 / 2).re ≤ ‖z ^ 2 / 2‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ 2 / 2 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
      _ ≤ ρ ^ 2 / 2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by norm_num)
  have him_arg : |((kHerm ℓ : ℂ) * z).im| = kHerm ℓ * |z.im| := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_of_pos (kHerm_pos ℓ)]
  have hmain_bd : ‖(((phiHerm ℓ).eval 0 : ℝ) : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
      (((phiHerm ℓ).derivative.eval 0 / kHerm ℓ : ℝ) : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z)‖ ≤
      Real.sqrt 2 * Real.exp (kHerm ℓ * |z.im|) := by
    have hc := norm_cos_le_exp_abs_im ((kHerm ℓ : ℂ) * z)
    have hs := norm_sin_le_exp_abs_im ((kHerm ℓ : ℂ) * z)
    rw [him_arg] at hc hs
    calc _ ≤ ‖(((phiHerm ℓ).eval 0 : ℝ) : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z)‖ +
          ‖(((phiHerm ℓ).derivative.eval 0 / kHerm ℓ : ℝ) : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z)‖ :=
          norm_add_le _ _
      _ = |(phiHerm ℓ).eval 0| * ‖Complex.cos ((kHerm ℓ : ℂ) * z)‖ +
          |(phiHerm ℓ).derivative.eval 0 / kHerm ℓ| * ‖Complex.sin ((kHerm ℓ : ℂ) * z)‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (|(phiHerm ℓ).eval 0| + |(phiHerm ℓ).derivative.eval 0 / kHerm ℓ|) *
            Real.exp (kHerm ℓ * |z.im|) := by
            have ha1 : 0 ≤ |(phiHerm ℓ).eval 0| := abs_nonneg _
            have ha2 : 0 ≤ |(phiHerm ℓ).derivative.eval 0 / kHerm ℓ| := abs_nonneg _
            nlinarith
      _ ≤ Real.sqrt 2 * Real.exp (kHerm ℓ * |z.im|) :=
            mul_le_mul_of_nonneg_right hUV_sum (Real.exp_pos _).le
  have herr_bd : ‖yTilde ℓ z - ((((phiHerm ℓ).eval 0 : ℝ) : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
      (((phiHerm ℓ).derivative.eval 0 / kHerm ℓ : ℝ) : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z))‖ ≤
      C₀ * Real.exp (kHerm ℓ * |z.im|) := by
    refine (hasymp z hz).trans ?_
    have hdiv : C₀ / kHerm ℓ ≤ C₀ := div_le_self (by positivity) (one_le_kHerm ℓ)
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hy_bd : ‖yTilde ℓ z‖ ≤ (Real.sqrt 2 + C₀) * Real.exp (kHerm ℓ * |z.im|) := by
    have htri := norm_le_norm_sub_add (yTilde ℓ z)
      ((((phiHerm ℓ).eval 0 : ℝ) : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
       (((phiHerm ℓ).derivative.eval 0 / kHerm ℓ : ℝ) : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z))
    linarith
  rw [hphi_eq, norm_mul]
  calc ‖Complex.exp (z ^ 2 / 2)‖ * ‖yTilde ℓ z‖
      ≤ Real.exp (ρ ^ 2 / 2) * ((Real.sqrt 2 + C₀) * Real.exp (kHerm ℓ * |z.im|)) :=
        mul_le_mul hexp_bd hy_bd (norm_nonneg _) (Real.exp_pos _).le
    _ = C * Real.exp (kHerm ℓ * |z.im|) := by dsimp only [C]; ring

/-- **Lemma 3.1(ii):** On every nondegenerate compact real interval `[a, b]` (`a < b`),
there exists `η > 0` independent of `ℓ` such that `∃ t ∈ [a, b], η ≤ ‖φ_ℓ(t)‖`. -/
theorem lem_3_1_real_lower {a b : ℝ} (hab : a < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ ℓ : ℕ, ∃ t ∈ Set.Icc a b, η ≤ ‖(phiHermC ℓ).eval (t : ℂ)‖ := by
  let ρ : ℝ := max |a| |b| + 1
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let C₀ : ℝ := Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)
  -- For large ℓ: k_ℓ (b - a) ≥ π and C₀ / k_ℓ ≤ 1/2 ⇒ ∃ t ∈ [a, b], 1/2 ≤ ‖φ_ℓ(t)‖
  have hlarge : ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ∃ t ∈ Set.Icc a b, (1 / 2 : ℝ) ≤ ‖(phiHermC ℓ).eval (t : ℂ)‖ := by
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp tendsto_kHerm)
      (max (Real.pi / (b - a)) (2 * C₀)))
    refine ⟨L₀, fun ℓ hℓ => ?_⟩
    have hk_big := hL₀ ℓ hℓ
    have hk_pi : Real.pi ≤ kHerm ℓ * (b - a) :=
      (div_le_iff₀ (sub_pos.mpr hab)).mp ((le_max_left _ _).trans hk_big)
    have hk_C : C₀ / kHerm ℓ ≤ 1 / 2 := by
      rw [div_le_iff₀ (kHerm_pos ℓ)]
      linarith [(le_max_right _ _).trans hk_big]
    obtain ⟨hUV, hasymp⟩ := lem_3_1_hermite_osc_asymp ℓ hρ
    let U : ℝ := (phiHerm ℓ).eval 0
    let V : ℝ := (phiHerm ℓ).derivative.eval 0 / kHerm ℓ
    -- Choose θ ∈ ℝ with cos θ = U, sin θ = V (using Complex.arg (U + V * I))
    let w : ℂ := (U : ℂ) + (V : ℂ) * Complex.I
    have hw_norm : ‖w‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      rw [hUV, Real.sqrt_one]
    let θ : ℝ := Complex.arg w
    have hU_cos : Real.cos θ = U := by
      have := Complex.cos_arg (show w ≠ 0 by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm)
      simpa [θ, w, hw_norm] using this
    have hV_sin : Real.sin θ = V := by
      have := Complex.sin_arg w
      simpa [θ, w, hw_norm] using this
    -- Since k_ℓ b - θ - (k_ℓ a - θ) = k_ℓ (b - a) ≥ π, there is an integer m with m * π ∈ [k_ℓ a - θ, k_ℓ b - θ]
    let m : ℤ := ⌈(kHerm ℓ * a - θ) / Real.pi⌉
    let t : ℝ := ((m : ℝ) * Real.pi + θ) / kHerm ℓ
    have ht_lo : a ≤ t := by
      dsimp only [t, m]
      rw [le_div_iff₀ (kHerm_pos ℓ)]
      have hm := Int.le_ceil ((kHerm ℓ * a - θ) / Real.pi)
      have h1 := (div_le_iff₀ Real.pi_pos).mp hm
      linarith
    have ht_hi : t ≤ b := by
      dsimp only [t, m]
      rw [div_le_iff₀ (kHerm_pos ℓ)]
      have hm := (Int.ceil_lt_add_one ((kHerm ℓ * a - θ) / Real.pi)).le
      have h1 := mul_le_mul_of_nonneg_right hm Real.pi_pos.le
      rw [add_mul, one_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at h1
      linarith
    have ht_norm : ‖(t : ℂ)‖ ≤ ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      dsimp only [ρ]
      constructor
      · linarith [neg_abs_le a, le_max_left |a| |b|]
      · linarith [le_abs_self b, le_max_right |a| |b|]
    have htrig : U * Real.cos (kHerm ℓ * t) + V * Real.sin (kHerm ℓ * t) = Real.cos (kHerm ℓ * t - θ) := by
      rw [Real.cos_sub, ← hU_cos, ← hV_sin]; ring
    have hphase : kHerm ℓ * t - θ = (m : ℝ) * Real.pi := by
      dsimp only [t]
      field_simp [(kHerm_pos ℓ).ne']
      ring
    have habs_cos : |Real.cos ((m : ℝ) * Real.pi)| = 1 := by
      rw [Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]
    have herr := hasymp (t : ℂ) ht_norm
    simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at herr
    have hmain_eq : ((U : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * (t : ℂ)) +
        (V : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * (t : ℂ))) =
        ((Real.cos ((m : ℝ) * Real.pi) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, htrig, hphase]
    rw [hmain_eq] at herr
    have hy_ge : (1 / 2 : ℝ) ≤ ‖yTilde ℓ (t : ℂ)‖ := by
      have h1 : ‖((Real.cos ((m : ℝ) * Real.pi) : ℝ) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, habs_cos]
      have htri := norm_sub_norm_le ((Real.cos ((m : ℝ) * Real.pi) : ℝ) : ℂ) (yTilde ℓ (t : ℂ))
      rw [norm_sub_rev] at htri
      linarith
    have hphi_eq : ‖(phiHermC ℓ).eval (t : ℂ)‖ = Real.exp (t ^ 2 / 2) * ‖yTilde ℓ (t : ℂ)‖ := by
      unfold yTilde
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2 / 2).re = -(t ^ 2 / 2) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
          Complex.ofReal_re, neg_div]
      rw [hre, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    refine ⟨t, ⟨ht_lo, ht_hi⟩, ?_⟩
    rw [hphi_eq]
    have hexp1 : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith
  obtain ⟨L₀, hL₀⟩ := hlarge
  -- For each of the finitely many ℓ < L₀, phiHermC ℓ is nonzero so it has a non-root in [a, b]!
  have hsmall : ∀ ℓ : ℕ, ∃ t ∈ Set.Icc a b, 0 < ‖(phiHermC ℓ).eval (t : ℂ)‖ := by
    intro ℓ
    have hne : phiHermC ℓ ≠ 0 := by
      intro h0
      have hdeg := phiHerm_degree ℓ
      have h0' : phiHerm ℓ = 0 := by
        apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        simpa [phiHermC] using h0
      rw [h0', Polynomial.degree_zero] at hdeg
      exact WithBot.bot_ne_coe hdeg
    -- Since Set.Icc a b is infinite and (phiHermC ℓ).roots is finite, ∃ t ∈ [a, b], eval t ≠ 0
    have hinf : ((fun t : ℝ => (t : ℂ)) '' Set.Icc a b).Infinite :=
      (Set.Icc_infinite hab).image (Complex.ofReal_injective.injOn)
    have hfin : {z : ℂ | (phiHermC ℓ).eval z = 0}.Finite := by
      have hsub : {z : ℂ | (phiHermC ℓ).eval z = 0} ⊆ ((phiHermC ℓ).roots.toFinset : Set ℂ) := by
        intro z hz
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hz))
      exact (Finset.finite_toSet _).subset hsub
    obtain ⟨z, ⟨t, ht, rfl⟩, hnz⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨t, ht, norm_pos_iff.mpr hnz⟩
  choose t_small ht_small_mem ht_small_pos using hsmall
  let S : Finset ℝ := insert (1 / 2 : ℝ) ((Finset.range L₀).image (fun ℓ => ‖(phiHermC ℓ).eval (t_small ℓ : ℂ)‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := S.min' hSne
  have hη_pos : 0 < η := by
    have hmem := Finset.min'_mem S hSne
    change η ∈ S at hmem
    rcases Finset.mem_insert.mp hmem with hEq | hy'
    · rw [hEq]; norm_num
    · obtain ⟨ℓ, _, hEq⟩ := Finset.mem_image.mp hy'
      rw [← hEq]; exact ht_small_pos ℓ
  refine ⟨η, hη_pos, fun ℓ => ?_⟩
  by_cases hℓ : ℓ < L₀
  · refine ⟨t_small ℓ, ht_small_mem ℓ, Finset.min'_le S _ ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr hℓ, rfl⟩)
  · obtain ⟨t, ht, hge⟩ := hL₀ ℓ (Nat.le_of_not_lt hℓ)
    exact ⟨t, ht, (Finset.min'_le S (1 / 2) (Finset.mem_insert_self _ _)).trans hge⟩

/-- **Lemma 3.1(iii):** For every fixed `z : ℂ` with `0 < z.im`,
`Real.log ‖φ_ℓ(z)‖ / k_ℓ → z.im` as `ℓ → ∞`. -/
theorem lem_3_1_upper_half_growth {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun ℓ : ℕ => Real.log ‖(phiHermC ℓ).eval z‖ / kHerm ℓ) atTop (𝓝 z.im) := by
  let ρ : ℝ := ‖z‖ + 1
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hzρ : ‖z‖ ≤ ρ := by dsimp only [ρ]; linarith
  let C₀ : ℝ := Real.sqrt 2 * ρ ^ 3 * Real.exp (ρ ^ 3)
  -- For large ℓ: 1/4 ≤ |yTilde ℓ z| * exp(-k_ℓ * z.im) ≤ 2
  have hbounds : ∀ᶠ (ℓ : ℕ) in atTop,
      (1 / 8 : ℝ) * Real.exp (kHerm ℓ * z.im) ≤ ‖yTilde ℓ z‖ ∧
      ‖yTilde ℓ z‖ ≤ 2 * Real.exp (kHerm ℓ * z.im) := by
    have h1 : ∀ᶠ (ℓ : ℕ) in atTop, 4 * C₀ ≤ kHerm ℓ :=
      (Filter.tendsto_atTop.mp tendsto_kHerm) (4 * C₀)
    have h2 : ∀ᶠ (ℓ : ℕ) in atTop, Real.log 4 / (2 * z.im) ≤ kHerm ℓ :=
      (Filter.tendsto_atTop.mp tendsto_kHerm) (Real.log 4 / (2 * z.im))
    filter_upwards [h1, h2] with ℓ hℓ1 hℓ2
    obtain ⟨hUV, hasymp⟩ := lem_3_1_hermite_osc_asymp ℓ hρ
    let U : ℝ := (phiHerm ℓ).eval 0
    let V : ℝ := (phiHerm ℓ).derivative.eval 0 / kHerm ℓ
    let w : ℂ := (U : ℂ) + (V : ℂ) * Complex.I
    have hw_norm : ‖w‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      rw [hUV, Real.sqrt_one]
    have hdecomp : (U : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
        (V : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z) =
        (1 / 2 : ℂ) * (w * Complex.exp (-(Complex.I * ((kHerm ℓ : ℂ) * z))) +
          ((U : ℂ) - (V : ℂ) * Complex.I) * Complex.exp (Complex.I * ((kHerm ℓ : ℂ) * z))) := by
      rw [Complex.cos, Complex.sin]
      dsimp only [w]
      have hmul1 : ((kHerm ℓ : ℂ) * z) * Complex.I = Complex.I * ((kHerm ℓ : ℂ) * z) := mul_comm _ _
      have hmul2 : -((kHerm ℓ : ℂ) * z) * Complex.I = -(Complex.I * ((kHerm ℓ : ℂ) * z)) := by ring
      rw [hmul1, hmul2]
      generalize Complex.exp (Complex.I * ((kHerm ℓ : ℂ) * z)) = e1
      generalize Complex.exp (-(Complex.I * ((kHerm ℓ : ℂ) * z))) = e2
      ring_nf
    have hnorm_dom : ‖(1 / 2 : ℂ) * (w * Complex.exp (-(Complex.I * ((kHerm ℓ : ℂ) * z))))‖ =
        (1 / 2 : ℝ) * Real.exp (kHerm ℓ * z.im) := by
      rw [norm_mul, norm_mul, hw_norm, one_mul, Complex.norm_exp]
      have hre : (-(Complex.I * ((kHerm ℓ : ℂ) * z))).re = kHerm ℓ * z.im := by simp
      rw [hre]
      norm_num
    have hnorm_sub : ‖(1 / 2 : ℂ) * (((U : ℂ) - (V : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((kHerm ℓ : ℂ) * z)))‖ =
        (1 / 2 : ℝ) * Real.exp (-(kHerm ℓ * z.im)) := by
      have hwbar : ‖(U : ℂ) - (V : ℂ) * Complex.I‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero,
          Complex.sub_im, Complex.mul_im, add_zero, zero_sub, neg_sq]
        rw [hUV, Real.sqrt_one]
      rw [norm_mul, norm_mul, hwbar, one_mul, Complex.norm_exp]
      have hre : (Complex.I * ((kHerm ℓ : ℂ) * z)).re = -(kHerm ℓ * z.im) := by simp
      rw [hre]
      norm_num
    have hsmall_exp : Real.exp (-(kHerm ℓ * z.im)) ≤ (1 / 4 : ℝ) * Real.exp (kHerm ℓ * z.im) := by
      have h2kz : Real.log 4 ≤ 2 * (kHerm ℓ * z.im) := by
        have := (div_le_iff₀ (by linarith : 0 < 2 * z.im)).mp hℓ2
        linarith
      have h4 : (4 : ℝ) ≤ Real.exp (2 * (kHerm ℓ * z.im)) := by
        calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (2 * (kHerm ℓ * z.im)) := Real.exp_le_exp.mpr h2kz
      have hmul := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(kHerm ℓ * z.im))).le
      rw [← Real.exp_add, show 2 * (kHerm ℓ * z.im) + -(kHerm ℓ * z.im) = kHerm ℓ * z.im by ring] at hmul
      linarith
    have herr := hasymp z hzρ
    rw [abs_of_pos hz] at herr
    have herr_le : (C₀ / kHerm ℓ) * Real.exp (kHerm ℓ * z.im) ≤
        (1 / 4 : ℝ) * Real.exp (kHerm ℓ * z.im) := by
      have hC : C₀ / kHerm ℓ ≤ 1 / 4 := by
        rw [div_le_iff₀ (kHerm_pos ℓ)]; linarith
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    let A : ℂ := (1 / 2 : ℂ) * (w * Complex.exp (-(Complex.I * ((kHerm ℓ : ℂ) * z))))
    let B : ℂ := (1 / 2 : ℂ) * (((U : ℂ) - (V : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((kHerm ℓ : ℂ) * z)))
    let E : ℂ := yTilde ℓ z - (A + B)
    have hAB : (U : ℂ) * Complex.cos ((kHerm ℓ : ℂ) * z) +
        (V : ℂ) * Complex.sin ((kHerm ℓ : ℂ) * z) = A + B := by
      rw [hdecomp]; dsimp only [A, B]; ring
    have hE_bd : ‖E‖ ≤ (1 / 4 : ℝ) * Real.exp (kHerm ℓ * z.im) := by
      dsimp only [E]; rw [← hAB]; exact herr.trans herr_le
    have hB_bd : ‖B‖ ≤ (1 / 8 : ℝ) * Real.exp (kHerm ℓ * z.im) := by
      dsimp only [B]; rw [hnorm_sub]; linarith
    have hy_eq : yTilde ℓ z = A + B + E := by dsimp only [E]; ring
    constructor
    · have htri : ‖A‖ - ‖B + E‖ ≤ ‖A + (B + E)‖ := by
        have h1 := norm_sub_norm_le A (-(B + E))
        rw [sub_neg_eq_add, norm_neg] at h1
        linarith
      have hBE : ‖B + E‖ ≤ ‖B‖ + ‖E‖ := norm_add_le B E
      have hA_eq : ‖A‖ = (1 / 2 : ℝ) * Real.exp (kHerm ℓ * z.im) := hnorm_dom
      have hrew : A + (B + E) = yTilde ℓ z := by rw [hy_eq]; ring
      rw [hrew] at htri
      linarith
    · rw [hy_eq]
      have h1 := norm_add_le (A + B) E
      have h2 := norm_add_le A B
      linarith [hnorm_dom, hB_bd, hE_bd, Real.exp_pos (kHerm ℓ * z.im)]
  -- Squeeze theorem from hbounds!
  let c₀ : ℝ := (z ^ 2 / 2).re
  have hphi_norm : ∀ ℓ, ‖(phiHermC ℓ).eval z‖ = Real.exp c₀ * ‖yTilde ℓ z‖ := by
    intro ℓ
    have hphi_eq : (phiHermC ℓ).eval z = Complex.exp (z ^ 2 / 2) * yTilde ℓ z := by
      unfold yTilde
      rw [← mul_assoc, ← Complex.exp_add, show z ^ 2 / 2 + -(z ^ 2) / 2 = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [hphi_eq, norm_mul, Complex.norm_exp]
  have hlow_lim : Tendsto (fun ℓ : ℕ => z.im + (c₀ + Real.log (1 / 8)) / kHerm ℓ) atTop (𝓝 z.im) := by
    have hdiv : Tendsto (fun ℓ : ℕ => (c₀ + Real.log (1 / 8)) / kHerm ℓ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_kHerm
    simpa using tendsto_const_nhds.add hdiv
  have hhi_lim : Tendsto (fun ℓ : ℕ => z.im + (c₀ + Real.log 2) / kHerm ℓ) atTop (𝓝 z.im) := by
    have hdiv : Tendsto (fun ℓ : ℕ => (c₀ + Real.log 2) / kHerm ℓ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_kHerm
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
  · filter_upwards [hbounds] with ℓ ⟨hlo, _⟩
    have hy_pos : 0 < ‖yTilde ℓ z‖ := lt_of_lt_of_le (by positivity) hlo
    rw [hphi_norm ℓ, Real.log_mul (Real.exp_pos _).ne' hy_pos.ne', Real.log_exp]
    have hlog_lo : Real.log (1 / 8) + kHerm ℓ * z.im ≤ Real.log ‖yTilde ℓ z‖ := by
      calc Real.log (1 / 8) + kHerm ℓ * z.im
          = Real.log ((1 / 8 : ℝ) * Real.exp (kHerm ℓ * z.im)) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ Real.log ‖yTilde ℓ z‖ := Real.log_le_log (by positivity) hlo
    have hk := kHerm_pos ℓ
    rw [show z.im + (c₀ + Real.log (1 / 8)) / kHerm ℓ =
        (c₀ + (Real.log (1 / 8) + kHerm ℓ * z.im)) / kHerm ℓ by field_simp [hk.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  · filter_upwards [hbounds] with ℓ ⟨hlo, hhi⟩
    have hy_pos : 0 < ‖yTilde ℓ z‖ := lt_of_lt_of_le (by positivity) hlo
    rw [hphi_norm ℓ, Real.log_mul (Real.exp_pos _).ne' hy_pos.ne', Real.log_exp]
    have hlog_hi : Real.log ‖yTilde ℓ z‖ ≤ Real.log 2 + kHerm ℓ * z.im := by
      calc Real.log ‖yTilde ℓ z‖
          ≤ Real.log (2 * Real.exp (kHerm ℓ * z.im)) := Real.log_le_log hy_pos hhi
        _ = Real.log 2 + kHerm ℓ * z.im := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hk := kHerm_pos ℓ
    rw [show z.im + (c₀ + Real.log 2) / kHerm ℓ =
        (c₀ + (Real.log 2 + kHerm ℓ * z.im)) / kHerm ℓ by field_simp [hk.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hk.le

end SpechtDisk
