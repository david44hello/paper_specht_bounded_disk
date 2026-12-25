module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

@[expose] public section

/-!
# Core Complex-Analytic Infrastructure

Pure-Mathlib complex-analytic engine shared by Theorem 1.1 and Theorem 1.4:
1. Polynomial argument principle and polynomial Rouché's theorem (`polynomial_rouche`),
2. Harnack's inequality on a disk (`harnack_disk`),
3. Holomorphic logarithm on an open disk (`exists_analyticOnNhd_re_eq_log_norm_of_ball`).
-/

noncomputable section

open Polynomial Metric Filter Complex
open scoped Topology ComplexConjugate

namespace SpechtDisk

/-! ### 1. Polynomial argument principle and Rouché's theorem -/

private theorem integral_root_kernel {c w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ∉ sphere c r) :
    (∮ z in C(c, r), (z - w)⁻¹) = if dist w c < r then 2 * Real.pi * Complex.I else 0 := by
  by_cases hin : dist w c < r
  · rw [ite_eq_left hin]
    exact circleIntegral.integral_sub_inv_of_mem_ball hin
  · rw [ite_eq_right hin]
    have hout : w ∉ closedBall c r := fun h => hw (mem_sphere.mpr
      (le_antisymm (mem_closedBall.mp h) (le_of_not_gt hin)))
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (closedBall c r) :=
      (differentiableOn_id.sub_const w).inv fun z hz =>
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hout)
    exact (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le

private theorem integral_of_root_factors (c : ℂ) (r : ℝ) (hr : 0 < r) (a : ℂ)
    (s : Multiset ℂ) (p : Polynomial ℂ) (hfac : p = C a * (s.map (X - C ·)).prod)
    (hb : ∀ z ∈ sphere c r, p.eval z ≠ 0) :
    (∮ z in C(c, r), p.derivative.eval z / p.eval z) =
      2 * Real.pi * Complex.I * ((s.filter (fun z => ‖z - c‖ < r)).card : ℂ) := by
  induction s using Multiset.induction_on generalizing p with
  | empty =>
    subst p
    simp [circleIntegral]
  | cons w s ih =>
    let q := C a * (s.map (X - C ·)).prod
    have hp : p = (X - C w) * q := by rw [hfac]; simp [q, mul_left_comm]
    have hprod (z : ℂ) (hz : z ∈ sphere c r) : (z - w) * q.eval z ≠ 0 := by
      simpa [hp, eval_mul, eval_sub] using hb z hz
    have hw : w ∉ sphere c r := fun h => hprod w h (by simp)
    have hq (z : ℂ) (hz : z ∈ sphere c r) : q.eval z ≠ 0 := right_ne_zero_of_mul (hprod z hz)
    calc
      (∮ z in C(c, r), p.derivative.eval z / p.eval z) =
          ∮ z in C(c, r), (z - w)⁻¹ + q.derivative.eval z / q.eval z := by
        apply circleIntegral.integral_congr hr.le
        intro z hz
        have hzw : z - w ≠ 0 := left_ne_zero_of_mul (hprod z hz)
        simp only [hp, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
          eval_sub, eval_X, eval_C]
        field_simp [hzw, hq z hz]
      _ = (∮ z in C(c, r), (z - w)⁻¹) + ∮ z in C(c, r), q.derivative.eval z / q.eval z := by
        apply circleIntegral.integral_add
        · rw [circleIntegrable_sub_inv_iff, abs_of_pos hr]
          exact Or.inr hw
        · exact (q.derivative.continuousOn.div q.continuousOn hq).circleIntegrable hr.le
      _ = _ := by
        rw [integral_root_kernel hr hw, ih q rfl hq]
        simp only [dist_eq_norm]
        by_cases hin : ‖w - c‖ < r
        · simp [Multiset.filter_cons_of_pos, hin, mul_add, add_comm]
        · simp [Multiset.filter_cons_of_neg, hin]

theorem polynomial_argument_principle (p : Polynomial ℂ) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hb : ∀ z ∈ sphere c r, p.eval z ≠ 0) :
    (∮ z in C(c, r), p.derivative.eval z / p.eval z) =
      2 * Real.pi * Complex.I * (rootCountInBall p c r : ℂ) := by
  unfold rootCountInBall
  exact integral_of_root_factors c r hr p.leadingCoeff p.roots p (IsAlgClosed.splits p).eq_prod_roots hb

/-- **Rouché's theorem for complex polynomials.**
If `‖Q(z) - P(z)‖ < ‖P(z)‖` everywhere on the circle `sphere c r` (`r > 0`), then `P` and `Q` have
the exact same number of roots (counted with multiplicity) in the open disk `ball c r`. -/
theorem polynomial_rouche {P Q : Polynomial ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hdom : ∀ z ∈ sphere c r, ‖Q.eval z - P.eval z‖ < ‖P.eval z‖) :
    rootCountInBall P c r = rootCountInBall Q c r := by
  have hPne : ∀ z ∈ sphere c r, P.eval z ≠ 0 := by
    intro z hz h0
    have := hdom z hz
    rw [h0, norm_zero] at this
    exact not_lt_of_ge (norm_nonneg _) this
  have hQne : ∀ z ∈ sphere c r, Q.eval z ≠ 0 := by
    intro z hz h0
    have := hdom z hz
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  let h : ℂ → ℂ := fun z => Q.eval z / P.eval z
  have hslit : ∀ z ∈ sphere c r, h z ∈ Complex.slitPlane := by
    intro z hz
    have hP0 : 0 < ‖P.eval z‖ := norm_pos_iff.mpr (hPne z hz)
    have hlt1 : ‖h z - 1‖ < 1 := by
      have hrew : h z - 1 = (Q.eval z - P.eval z) / P.eval z := by
        dsimp only [h]; field_simp [hPne z hz]
      rw [hrew, norm_div, div_lt_one hP0]
      exact hdom z hz
    left
    have hre : |(h z - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hlt1
    have hre' : (h z).re - 1 = (h z - 1).re := by simp
    linarith [(abs_lt.mp hre).1]
  have hderiv_log : ∀ z ∈ sphere c r,
      HasDerivAt (fun w => Complex.log (h w))
        (Q.derivative.eval z / Q.eval z - P.derivative.eval z / P.eval z) z := by
    intro z hz
    have hdP : HasDerivAt (fun w => P.eval w) (P.derivative.eval z) z := Polynomial.hasDerivAt P z
    have hdQ : HasDerivAt (fun w => Q.eval w) (Q.derivative.eval z) z := Polynomial.hasDerivAt Q z
    have hdh : HasDerivAt h
        ((Q.derivative.eval z * P.eval z - Q.eval z * P.derivative.eval z) / (P.eval z) ^ 2) z :=
      hdQ.div hdP (hPne z hz)
    have hdlog := hdh.clog (hslit z hz)
    convert hdlog using 1
    dsimp only [h]
    field_simp [hPne z hz, hQne z hz]
  have hint_zero :
      (∮ z in C(c, r), (Q.derivative.eval z / Q.eval z - P.derivative.eval z / P.eval z)) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le fun z hz =>
      (hderiv_log z hz).hasDerivWithinAt
  have hint_Q : CircleIntegrable (fun z => Q.derivative.eval z / Q.eval z) c r :=
    (Q.derivative.continuousOn.div Q.continuousOn hQne).circleIntegrable hr.le
  have hint_P : CircleIntegrable (fun z => P.derivative.eval z / P.eval z) c r :=
    (P.derivative.continuousOn.div P.continuousOn hPne).circleIntegrable hr.le
  rw [circleIntegral.integral_sub hint_Q hint_P,
    polynomial_argument_principle Q c r hr hQne,
    polynomial_argument_principle P c r hr hPne] at hint_zero
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have heq : (rootCountInBall Q c r : ℂ) = (rootCountInBall P c r : ℂ) := by
    apply mul_left_cancel₀ h2piI
    exact sub_eq_zero.mp hint_zero
  exact (Nat.cast_injective heq).symm

/-! ### 2. Harnack's inequality on a disk -/

theorem harnack_disk (f : ℂ → ℝ) (c z : ℂ) (R : ℝ)
    (hf : InnerProductSpace.HarmonicContOnCl f (ball c R))
    (hn : ∀ w ∈ sphere c R, 0 ≤ f w) (hz : z ∈ ball c R) :
    (R - ‖z - c‖) / (R + ‖z - c‖) * f c ≤ f z ∧
      f z ≤ (R + ‖z - c‖) / (R - ‖z - c‖) * f c := by
  have hR := pos_of_mem_ball hz
  let K := Complex.re ∘ herglotzRieszKernel c z
  let lo := (R - ‖z - c‖) / (R + ‖z - c‖)
  let hi := (R + ‖z - c‖) / (R - ‖z - c‖)
  have hfc : ContinuousOn f (sphere c |R|) := by
    rw [abs_of_pos hR]
    exact hf.continuousOn_ball.mono sphere_subset_closedBall
  have hzoff : z ∉ sphere c |R| := by
    rw [abs_of_pos hR, mem_sphere]
    exact (mem_ball.mp hz).ne
  have hK : ContinuousOn K (sphere c |R|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hzoff)
  have hweighted : CircleIntegrable (K • f) c R := (hK.smul hfc).circleIntegrable'
  have hscalar (a : ℝ) : CircleIntegrable (a • f) c R :=
    (continuousOn_const.smul hfc).circleIntegrable'
  have hmean : Real.circleAverage f c R = f c :=
    InnerProductSpace.HarmonicContOnCl.circleAverage_eq (by simpa [abs_of_pos hR] using hf)
  have hpoisson : Real.circleAverage (K • f) c R = f z :=
    hf.circleAverage_re_herglotzRieszKernel_smul hz
  have lower : Real.circleAverage (lo • f) c R ≤ Real.circleAverage (K • f) c R := by
    apply Real.circleAverage_mono (hscalar lo) hweighted
    rw [abs_of_pos hR]
    intro w hw
    have hkernel : lo ≤ K w := by
      simpa only [K, Function.comp_apply, lo, herglotzRieszKernel_def] using
        le_re_herglotzRieszKernel hw hz
    exact mul_le_mul_of_nonneg_right hkernel (hn w hw)
  have upper : Real.circleAverage (K • f) c R ≤ Real.circleAverage (hi • f) c R := by
    apply Real.circleAverage_mono hweighted (hscalar hi)
    rw [abs_of_pos hR]
    intro w hw
    have hkernel : K w ≤ hi := by
      simpa only [K, Function.comp_apply, hi, herglotzRieszKernel_def] using
        re_herglotzRieszKernel_le hw hz
    exact mul_le_mul_of_nonneg_right hkernel (hn w hw)
  rw [hpoisson] at lower upper
  simpa only [Real.circleAverage_smul, hmean, smul_eq_mul] using And.intro lower upper

/-! ### 3. Holomorphic logarithm on an open disk -/

/-- Any nonvanishing holomorphic function on an open disk admits an analytic function `h` whose
real part equals `Real.log ‖g z‖`, imaginary part vanishes at the center `c`, and derivative equals
`deriv g z / g z`. -/
theorem exists_analyticOnNhd_re_eq_log_norm_of_ball {c : ℂ} {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball c R)) (hne : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball c R) ∧
      (∀ z ∈ ball c R, (h z).re = Real.log ‖g z‖) ∧
      (h c).im = 0 ∧
      (∀ z ∈ ball c R, deriv h z = deriv g z / g z) := by
  have hsc : IsSimplyConnected (ball c R) := by
    let _ : ContractibleSpace (ball c R) :=
      (convex_ball c R).contractibleSpace (nonempty_ball.mpr hR)
    show SimplyConnectedSpace (ball c R)
    exact inferInstance
  have hnot0 : (0 : ℂ) ∉ g '' ball c R := by
    rintro ⟨z, hz, h0⟩
    exact hne z hz h0
  obtain ⟨f₀, hf₀_cont, hf₀_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hg.continuousOn hnot0
  have hf₀_exp' : ∀ z ∈ ball c R, Complex.exp (f₀ z) = g z := fun z hz => hf₀_exp hz
  have hf₀_anal : AnalyticOnNhd ℂ f₀ (ball c R) := by
    intro z₀ hz₀
    have hg0 : g z₀ ≠ 0 := hne z₀ hz₀
    have hcont_ratio : ContinuousAt (fun z => g z / g z₀) z₀ :=
      ((hg z₀ hz₀).continuousAt).div_const (g z₀)
    have hval1 : g z₀ / g z₀ = 1 := div_self hg0
    have hslit1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl zero_lt_one
    have hopen_slit : IsOpen Complex.slitPlane := Complex.isOpen_slitPlane
    have hnbhd1 : ∀ᶠ z : ℂ in 𝓝 z₀, g z / g z₀ ∈ Complex.slitPlane :=
      hcont_ratio.preimage_mem_nhds (hopen_slit.mem_nhds (hval1.symm ▸ hslit1))
    have hnbhd_ball : ∀ᶠ z : ℂ in 𝓝 z₀, z ∈ ball c R := isOpen_ball.mem_nhds hz₀
    have hcont_diff : ContinuousAt (fun z => f₀ z - f₀ z₀ - Complex.log (g z / g z₀)) z₀ := by
      have hf0_at : ContinuousAt f₀ z₀ := hf₀_cont.continuousAt (isOpen_ball.mem_nhds hz₀)
      have hlog_at : ContinuousAt (fun z => Complex.log (g z / g z₀)) z₀ :=
        hcont_ratio.clog (hval1.symm ▸ hslit1)
      exact (hf0_at.sub continuousAt_const).sub hlog_at
    have hdiff0 : f₀ z₀ - f₀ z₀ - Complex.log (g z₀ / g z₀) = 0 := by
      simp [hval1]
    have hnbhd_small : ∀ᶠ z : ℂ in 𝓝 z₀,
        ‖f₀ z - f₀ z₀ - Complex.log (g z / g z₀)‖ < 2 * Real.pi := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := hcont_diff.eventually (Metric.ball_mem_nhds _ h2pi)
      filter_upwards [this] with z hz
      simpa [hdiff0, dist_eq_norm] using hz
    have heq_ev : ∀ᶠ z : ℂ in 𝓝 z₀, f₀ z = f₀ z₀ + Complex.log (g z / g z₀) := by
      filter_upwards [hnbhd_ball, hnbhd1, hnbhd_small] with z hzB hzS hzlt
      have hexp1 : Complex.exp (f₀ z - f₀ z₀ - Complex.log (g z / g z₀)) = 1 := by
        rw [Complex.exp_sub, Complex.exp_sub, hf₀_exp' z hzB, hf₀_exp' z₀ hz₀,
          Complex.exp_log (Complex.slitPlane_ne_zero hzS)]
        exact div_self (div_ne_zero (hne z hzB) hg0)
      rw [Complex.exp_eq_one_iff] at hexp1
      obtain ⟨k, hk⟩ := hexp1
      have hknorm : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ < 2 * Real.pi := by
        rwa [← hk]
      simp only [norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hknorm
      have hklt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hk0 : k = 0 := by
        have hklt' : (|k| : ℝ) < 1 := by exact_mod_cast hklt
        have hklt'' : |k| < 1 := by exact_mod_cast hklt'
        exact Int.abs_lt_one_iff.mp hklt''
      rw [hk0, Int.cast_zero, zero_mul] at hk
      linear_combination hk
    have hanal_rhs : AnalyticAt ℂ (fun z => f₀ z₀ + Complex.log (g z / g z₀)) z₀ := by
      have hU : IsOpen ((fun z => g z / g z₀) ⁻¹' Complex.slitPlane ∩ ball c R) := by
        rw [Set.inter_comm]
        exact (hg.continuousOn.div_const (g z₀)).isOpen_inter_preimage isOpen_ball hopen_slit
      have hdiff_on : DifferentiableOn ℂ (fun z => f₀ z₀ + Complex.log (g z / g z₀))
          ((fun z => g z / g z₀) ⁻¹' Complex.slitPlane ∩ ball c R) := by
        intro z hz
        have hdz : DifferentiableAt ℂ (fun w => g w / g z₀) z :=
          (hg z hz.2).differentiableAt.div_const (g z₀)
        exact ((differentiableAt_const _).add (hdz.clog hz.1)).differentiableWithinAt
      have hz0U : z₀ ∈ (fun z => g z / g z₀) ⁻¹' Complex.slitPlane ∩ ball c R :=
        ⟨by simp [hval1, hslit1], hz₀⟩
      exact hdiff_on.analyticAt (hU.mem_nhds hz0U)
    exact hanal_rhs.congr (heq_ev.mono fun _ h => h.symm)
  have hderiv : ∀ z ∈ ball c R, deriv f₀ z = deriv g z / g z := by
    intro z hz
    have hdf : HasDerivAt f₀ (deriv f₀ z) z := (hf₀_anal z hz).differentiableAt.hasDerivAt
    have hdexp : HasDerivAt (fun w => Complex.exp (f₀ w)) (Complex.exp (f₀ z) * deriv f₀ z) z :=
      (Complex.hasDerivAt_exp (f₀ z)).comp z hdf
    have hev : (fun w => Complex.exp (f₀ w)) =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hf₀_exp' w hw
    have hdg : HasDerivAt g (Complex.exp (f₀ z) * deriv f₀ z) z :=
      hdexp.congr_of_eventuallyEq hev.symm
    have heq := hdg.deriv
    rw [hf₀_exp' z hz] at heq
    rw [heq]
    field_simp [hne z hz]
  let h : ℂ → ℂ := fun z => f₀ z - ((f₀ c).im : ℂ) * Complex.I
  refine ⟨h, fun z hz => (hf₀_anal z hz).sub analyticAt_const, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · have hre : (h z).re = (f₀ z).re := by simp [h]
    rw [hre, ← Real.log_exp (f₀ z).re, ← Complex.norm_exp (f₀ z), hf₀_exp' z hz]
  · simp [h]
  · have hd : HasDerivAt h (deriv f₀ z) z :=
      ((hf₀_anal z hz).differentiableAt.hasDerivAt).sub_const (((f₀ c).im : ℂ) * Complex.I)
    rw [hd.deriv, hderiv z hz]

end SpechtDisk
