module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.AnalyticCore
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

/-!
# Compactness, Symmetry, and Zero-Factorization Lemmas

Builds on `SpechtDisk.AnalyticCore`:
- `exists_circle_disjoint_finset`: select a radius in `(r₁, r₂)` avoiding a finite set of points,
- `im_deriv_eq_zero_of_re_conj_symm` and `re_eq_zero_of_re_conj_symm_of_real_zero`:
  real-axis derivative and vanishing consequences of conjugation symmetry `Re h(z̄) = Re h(z)`,
- `holomorphic_log_compactness`: Harnack + Borel--Carathéodory + Taylor-coefficient Cantor
  diagonalization on an open disk,
- `poly_factor_zeros_in_ball`: subsequential extraction of the monic zero polynomial `Z_m`
  and nonvanishing cofactor `g_m` of a sequence of polynomials with uniformly bounded zero counts.
-/

noncomputable section

open Polynomial Metric Filter Complex Finset
open scoped Topology ComplexConjugate

namespace SpechtDisk

/-! ### 1. Avoiding a finite set with a circle -/

theorem exists_circle_disjoint_finset (c : ℂ) {r₁ r₂ : ℝ} (hr : r₁ < r₂) (E : Finset ℂ) :
    ∃ ρ : ℝ, r₁ < ρ ∧ ρ < r₂ ∧ ∀ z ∈ E, ‖z - c‖ ≠ ρ := by
  let S : Set ℝ := (E.image (fun z : ℂ => ‖z - c‖) : Set ℝ)
  have hSfin : S.Finite := Finset.finite_toSet _
  have hIinf : (Set.Ioo r₁ r₂).Infinite := Set.Ioo_infinite hr
  have hne : (Set.Ioo r₁ r₂ \ S).Nonempty := (hIinf.sdiff hSfin).nonempty
  obtain ⟨ρ, hρI, hρS⟩ := hne
  refine ⟨ρ, hρI.1, hρI.2, fun z hz hEq => hρS ?_⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, hEq⟩)

/-! ### 2. Conjugation symmetry and identity lemmas -/

/-- If `h` is analytic on `ball (x₀ : ℂ) R` (`x₀ : ℝ`, `R > 0`) and `Re h(z̄) = Re h(z)` on the
disk, then `Im (deriv h x) = 0` for every real `x` in `(x₀ - R, x₀ + R)`. -/
theorem im_deriv_eq_zero_of_re_conj_symm {x₀ R : ℝ} (_hR : 0 < R) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (x₀ : ℂ) R))
    (hsym : ∀ z ∈ ball (x₀ : ℂ) R, (h (conj z)).re = (h z).re)
    {x : ℝ} (hx : |x - x₀| < R) :
    (deriv h (x : ℂ)).im = 0 := by
  have hxmem : (x : ℂ) ∈ ball (x₀ : ℂ) R := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hd : HasDerivAt h (deriv h (x : ℂ)) (x : ℂ) :=
    (hh (x : ℂ) hxmem).differentiableAt.hasDerivAt
  -- Along t ↦ x + i*t (t ∈ ℝ): derivative of Re h(x + i*t) at t = 0 is -(deriv h x).im
  let γp : ℝ → ℂ := fun t => (x : ℂ) + (t : ℂ) * Complex.I
  let γm : ℝ → ℂ := fun t => (x : ℂ) - (t : ℂ) * Complex.I
  have hd_p : HasDerivAt (fun t : ℝ => (h (γp t)).re) (-(deriv h (x : ℂ)).im) 0 := by
    have hγ : HasDerivAt γp Complex.I 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      simpa [γp] using (h1.mul_const Complex.I).const_add (x : ℂ)
    have hcomp : HasDerivAt (h ∘ γp) (Complex.I * deriv h (x : ℂ)) 0 := by
      have hd' : HasDerivAt h (deriv h (x : ℂ)) (γp 0) := by simpa [γp] using hd
      exact hd'.scomp (0 : ℝ) hγ
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hval : Complex.reCLM (Complex.I * deriv h (x : ℂ)) = -(deriv h (x : ℂ)).im := by
      simp [Complex.reCLM_apply]
    rw [hval] at hre
    exact hre
  have hd_m : HasDerivAt (fun t : ℝ => (h (γm t)).re) ((deriv h (x : ℂ)).im) 0 := by
    have hγ : HasDerivAt γm (-Complex.I) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) - (t : ℂ) * Complex.I) (0 - 1 * Complex.I) 0 :=
        (hasDerivAt_const (0 : ℝ) (x : ℂ)).sub (h1.mul_const Complex.I)
      simpa [γm] using h2
    have hcomp : HasDerivAt (h ∘ γm) ((-Complex.I) * deriv h (x : ℂ)) 0 := by
      have hd' : HasDerivAt h (deriv h (x : ℂ)) (γm 0) := by simpa [γm] using hd
      exact hd'.scomp (0 : ℝ) hγ
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have hval : Complex.reCLM ((-Complex.I) * deriv h (x : ℂ)) = (deriv h (x : ℂ)).im := by
      simp [Complex.reCLM_apply]
    rw [hval] at hre
    exact hre
  -- For small t, γp t ∈ ball (x₀ : ℂ) R and conj (γp t) = γm t, so Re h(γp t) = Re h(γm t)!
  have heq_ev : (fun t : ℝ => (h (γp t)).re) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => (h (γm t)).re) := by
    have hcont : ContinuousAt γp 0 := by fun_prop
    have h0 : γp 0 ∈ ball (x₀ : ℂ) R := by simpa [γp] using hxmem
    filter_upwards [hcont.eventually (isOpen_ball.mem_nhds h0)] with t ht
    have hconj : conj (γp t) = γm t := by
      simp [γp, γm, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [← hconj]
    exact (hsym (γp t) ht).symm
  have hd_eq : -(deriv h (x : ℂ)).im = (deriv h (x : ℂ)).im :=
    hd_p.unique (hd_m.congr_of_eventuallyEq heq_ev)
  linarith

/-- If `h` is analytic on `ball (x₀ : ℂ) R` (`x₀ : ℝ`, `R > 0`), satisfies `Re h(z̄) = Re h(z)` on
the disk, and `Re h(x) = 0` on the real diameter `|x - x₀| < R`, then `Re h(z) = 0` on the whole
disk. -/
theorem re_eq_zero_of_re_conj_symm_of_real_zero {x₀ R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (x₀ : ℂ) R))
    (hsym : ∀ z ∈ ball (x₀ : ℂ) R, (h (conj z)).re = (h z).re)
    (hreal : ∀ x : ℝ, |x - x₀| < R → (h (x : ℂ)).re = 0) :
    ∀ z ∈ ball (x₀ : ℂ) R, (h z).re = 0 := by
  have hderiv_zero_real : ∀ x : ℝ, |x - x₀| < R → deriv h (x : ℂ) = 0 := by
    intro x hx
    have him := im_deriv_eq_zero_of_re_conj_symm hR hh hsym hx
    have hxmem : (x : ℂ) ∈ ball (x₀ : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hx
    have hd : HasDerivAt h (deriv h (x : ℂ)) (x : ℂ) :=
      (hh (x : ℂ) hxmem).differentiableAt.hasDerivAt
    have hd_re : HasDerivAt (fun t : ℝ => (h (t : ℂ)).re) (deriv h (x : ℂ)).re x := by
      have hc : HasDerivAt (fun t : ℝ => h (t : ℂ)) (deriv h (x : ℂ)) x := hd.comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
    have hev0 : (fun t : ℝ => (h (t : ℂ)).re) =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
      have hopen : IsOpen {t : ℝ | |t - x₀| < R} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact hreal t ht
    have hre0 : (deriv h (x : ℂ)).re = 0 :=
      hd_re.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev0)
    exact Complex.ext hre0 him
  have hd_anal : AnalyticOnNhd ℂ (deriv h) (ball (x₀ : ℂ) R) := hh.deriv
  have hfreq : ∃ᶠ (z : ℂ) in 𝓝[≠] (x₀ : ℂ), deriv h z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hVopen, hx₀V, hVU⟩ := hU
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hVopen (x₀ : ℂ) hx₀V
    let δ : ℝ := min (ε / 2) (R / 2)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (half_pos hR)
    refine ⟨((x₀ + δ : ℝ) : ℂ), hVU ⟨hεsub ?_, ?_⟩, hderiv_zero_real (x₀ + δ) ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub]
      simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hεpos)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hEq
      have hEq' : x₀ + δ = x₀ := Complex.ofReal_injective hEq
      linarith
    · rw [add_sub_cancel_left, abs_of_pos hδpos]
      exact (min_le_right _ _).trans_lt (half_lt_self hR)
  have hd_zero : Set.EqOn (deriv h) 0 (ball (x₀ : ℂ) R) :=
    hd_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (x₀ : ℂ) R).isPreconnected (mem_ball_self hR) hfreq
  have hconst : ∀ z ∈ ball (x₀ : ℂ) R, (h z).re = (h (x₀ : ℂ)).re := by
    intro z hz
    -- Segment γ(t) = x₀ + t * (z - x₀) for t ∈ [0, 1] lies inside convex ball (x₀ : ℂ) R
    let γ : ℝ → ℂ := fun t => (x₀ : ℂ) + (t : ℂ) * (z - (x₀ : ℂ))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ball (x₀ : ℂ) R := by
      intro t ht
      rw [mem_ball, dist_eq_norm]
      have hrew : γ t - (x₀ : ℂ) = (t : ℂ) * (z - (x₀ : ℂ)) := by simp [γ]
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hzn : ‖z - (x₀ : ℂ)‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      calc t * ‖z - (x₀ : ℂ)‖ ≤ 1 * ‖z - (x₀ : ℂ)‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < R := by linarith
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (h (γ s)).re) 0 t := by
      intro t ht
      have h1 : HasDerivAt γ (z - (x₀ : ℂ)) t := by
        have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - (x₀ : ℂ))
        simpa [γ] using this.const_add (x₀ : ℂ)
      have h2 : HasDerivAt h 0 (γ t) := by
        have := (hh (γ t) (hγ_mem t ht)).differentiableAt.hasDerivAt
        rwa [hd_zero (hγ_mem t ht)] at this
      have h3 : HasDerivAt (h ∘ γ) ((z - (x₀ : ℂ)) * 0) t := h2.scomp t h1
      rw [mul_zero] at h3
      have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3
      have h4' : HasDerivAt (fun s : ℝ => (h (γ s)).re) (Complex.reCLM 0) t := h4
      simpa only [map_zero] using h4'
    have hmvt := exists_hasDerivAt_eq_slope (fun s : ℝ => (h (γ s)).re) (fun _ => (0 : ℝ))
      (by norm_num : (0 : ℝ) < 1)
      (fun t ht => (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hγ_deriv t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨_, _, hslope⟩ := hmvt
    have hre_eq : (h (γ 1)).re = (h (γ 0)).re := by linarith
    simpa [γ] using hre_eq
  intro z hz
  rw [hconst z hz]
  exact hreal x₀ (by simpa using hR)

/-! ### 3. Cantor diagonalization & Holomorphic-log compactness -/

/-- Cantor diagonal extraction: given a sequence of points `a : ℕ → ℕ → ℂ` such that for each
coordinate `k`, `a · k` lies in a closed ball of radius `B k`, there exists a strictly increasing
`φ : ℕ → ℕ` and a limit sequence `L : ℕ → ℂ` with `a (φ m) k → L k` for every `k`. -/
private theorem exists_subseq_tendsto_coordwise (a : ℕ → ℕ → ℂ) (B : ℕ → ℝ)
    (hb : ∀ k m, ‖a m k‖ ≤ B k) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℂ), StrictMono φ ∧
      (∀ k, Tendsto (fun m => a (φ m) k) atTop (𝓝 (L k))) ∧
      (∀ k, ‖L k‖ ≤ B k) := by
  have step : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (ℓ : ℂ), StrictMono τ ∧
        Tendsto (fun m => a (ψ (τ m)) k) atTop (𝓝 ℓ) := by
    intro k ψ _
    have hcomp : IsCompact (closedBall (0 : ℂ) (B k)) := isCompact_closedBall 0 (B k)
    have hmem : ∀ m, a (ψ m) k ∈ closedBall (0 : ℂ) (B k) := fun m => by
      simpa [mem_closedBall_zero_iff] using hb k (ψ m)
    obtain ⟨ℓ, _, τ, hτ, hlim⟩ := hcomp.tendsto_subseq hmem
    exact ⟨τ, ℓ, hτ, hlim⟩
  -- Build nested subsequences `sub : ℕ → (ℕ → ℕ)` inductively
  let rec build : ℕ → {p : (ℕ → ℕ) × (ℕ → ℂ) // StrictMono p.1 ∧
      ∀ j ≤ 0, True} := fun _ => ⟨(id, fun _ => 0), strictMono_id, fun _ _ => trivial⟩
  -- Cleaner: define `seq : ℕ → Σ' (ψ : ℕ → ℕ), StrictMono ψ` via Nat.rec
  choose next_τ next_L hnext_mono hnext_lim using step
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev =>
      ⟨prev.1 ∘ next_τ k prev.1 prev.2, prev.2.comp (hnext_mono k prev.1 prev.2)⟩
  let L : ℕ → ℂ := fun k => next_L k (seq k).1 (seq k).2
  have hseq_tendsto : ∀ k, Tendsto (fun m => a ((seq (k + 1)).1 m) k) atTop (𝓝 (L k)) := fun k =>
    hnext_lim k (seq k).1 (seq k).2
  -- Monotonicity of diagonal: for any k ≤ n, (seq n).1 factors through (seq k).1 via a StrictMono map
  have hfactor : ∀ k n, k ≤ n →
      ∃ η : ℕ → ℕ, StrictMono η ∧ (seq n).1 = (seq k).1 ∘ η := by
    intro k n hkn
    induction hkn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m hkm ih =>
      obtain ⟨η, hηm, hηeq⟩ := ih
      refine ⟨η ∘ next_τ m (seq m).1 (seq m).2, hηm.comp (hnext_mono m (seq m).1 (seq m).2), ?_⟩
      exact congrArg (· ∘ next_τ m (seq m).1 (seq m).2) hηeq
  let φ : ℕ → ℕ := fun m => (seq m).1 m
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    change (seq m).1 m < (seq m).1 (next_τ m (seq m).1 (seq m).2 (m + 1))
    apply (seq m).2
    have hge : m + 1 ≤ next_τ m (seq m).1 (seq m).2 (m + 1) :=
      (hnext_mono m (seq m).1 (seq m).2).id_le (m + 1)
    omega
  have hφ_lim : ∀ k, Tendsto (fun m => a (φ m) k) atTop (𝓝 (L k)) := by
    intro k
    rw [Metric.tendsto_atTop] at *
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hseq_tendsto k)) ε hε
    refine ⟨max N (k + 1), fun m hm => ?_⟩
    have hkm : k + 1 ≤ m := le_of_max_le_right hm
    have hNm : N ≤ m := le_of_max_le_left hm
    obtain ⟨η, hηm, hηeq⟩ := hfactor (k + 1) m hkm
    have hφm : φ m = (seq (k + 1)).1 (η m) := congrFun hηeq m
    rw [hφm]
    exact hN (η m) (hNm.trans (hηm.id_le m))
  have hL_bd : ∀ k, ‖L k‖ ≤ B k := fun k =>
    le_of_tendsto (hφ_lim k).norm (Eventually.of_forall fun m => hb k (φ m))
  exact ⟨φ, L, hφ_strict, hφ_lim, hL_bd⟩

/-- Uniform convergence of Taylor series on compact subdisks from coordinatewise convergence
and uniform Cauchy bounds. -/
private theorem tendstoUniformlyOn_of_taylor_bounds {c : ℂ} {R : ℝ} (hR : 0 < R)
    {h : ℕ → ℂ → ℂ} (hh : ∀ m, AnalyticOnNhd ℂ (h m) (ball c R))
    (hbdd : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∀ z ∈ closedBall c r, ‖h m z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (h_lim : ℂ → ℂ), StrictMono φ ∧ AnalyticOnNhd ℂ h_lim (ball c R) ∧
      ∀ (Q : Set ℂ), IsCompact Q → Q ⊆ ball c R →
        TendstoUniformlyOn (fun m => h (φ m)) h_lim atTop Q ∧
        TendstoUniformlyOn (fun m => deriv (h (φ m))) (deriv h_lim) atTop Q := by
  -- Taylor coefficients a m k = iteratedDeriv k (h m) c / k!
  let a : ℕ → ℕ → ℂ := fun m k => iteratedDeriv k (h m) c / (Nat.factorial k : ℂ)
  -- Cauchy bound on any r ∈ (0, R): ‖a m k‖ ≤ C / r ^ k
  have hcauchy : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ m k, ‖a m k‖ ≤ C / r ^ k := by
    intro r hr hrR
    obtain ⟨C, hC0, hC⟩ := hbdd r hr hrR
    refine ⟨C, hC0, fun m k => ?_⟩
    have hdiff : DiffContOnCl ℂ (h m) (ball c r) := by
      have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
      exact ((hh m).mono hsub).differentiableOn.mono closure_ball_subset_closedBall |>.diffContOnCl
    have hsphere : ∀ z ∈ sphere c r, ‖h m z‖ ≤ C := fun z hz => hC m z (sphere_subset_closedBall hz)
    have hiter := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hdiff hsphere
    dsimp only [a]
    rw [norm_div, Complex.norm_natCast]
    have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hfac]
    calc ‖iteratedDeriv k (h m) c‖
        ≤ (Nat.factorial k : ℝ) * C / r ^ k := by
          simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hiter
      _ = C / r ^ k * (Nat.factorial k : ℝ) := by ring
  -- Pick one fixed r₀ = R / 2 for coordinatewise compactness bound
  obtain ⟨C₀, hC₀0, hC₀⟩ := hcauchy (R / 2) (half_pos hR) (half_lt_self hR)
  obtain ⟨φ, L, hφ_mono, hL_lim, _⟩ :=
    exists_subseq_tendsto_coordwise a (fun k => C₀ / (R / 2) ^ k) (fun k m => hC₀ m k)
  -- L k satisfies the same Cauchy bound for EVERY r ∈ (0, R)
  have hL_cauchy : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖L k‖ ≤ C / r ^ k := by
    intro r hr hrR
    obtain ⟨C, hC0, hC⟩ := hcauchy r hr hrR
    exact ⟨C, hC0, fun k => le_of_tendsto (hL_lim k).norm (Eventually.of_forall fun m => hC (φ m) k)⟩
  -- Define h_lim(z) = ∑' k, L k * (z - c) ^ k
  let h_lim : ℂ → ℂ := fun z => ∑' k : ℕ, L k * (z - c) ^ k
  -- Show h m (z) = ∑' k, a m k * (z - c) ^ k on ball c R via Complex.hasSum_taylorSeries_on_ball
  have hseries_m : ∀ m, ∀ z ∈ ball c R, HasSum (fun k : ℕ => a m k * (z - c) ^ k) (h m z) := by
    intro m z hz
    have hsum := Complex.hasSum_taylorSeries_on_ball ((hh m).differentiableOn) hz
    convert hsum using 1
    ext k
    dsimp only [a]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  -- Show uniform convergence on every closedBall c r₀ (r₀ < R)
  have hunif_ball : ∀ r₀ : ℝ, 0 < r₀ → r₀ < R →
      TendstoUniformlyOn (fun m => h (φ m)) h_lim atTop (closedBall c r₀) := by
    intro r₀ hr₀ hr₀R
    let r : ℝ := (r₀ + R) / 2
    have hr₀r : r₀ < r := by dsimp only [r]; linarith
    have hrR : r < R := by dsimp only [r]; linarith
    have hr0 : 0 < r := hr₀.trans hr₀r
    obtain ⟨C, hC0, hCm⟩ := hcauchy r hr0 hrR
    have hCL : ∀ k, ‖L k‖ ≤ C / r ^ k := fun k =>
      le_of_tendsto (hL_lim k).norm (Eventually.of_forall fun m => hCm (φ m) k)
    let q : ℝ := r₀ / r
    have hq0 : 0 ≤ q := div_nonneg hr₀.le hr0.le
    have hq1 : q < 1 := (div_lt_one hr0).mpr hr₀r
    have hsumm_q : Summable (fun k : ℕ => C * q ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left C
    have hdiv_pow : ∀ (x y z : ℝ) (k : ℕ), (x / y ^ k) * z ^ k = x * (z / y) ^ k :=
      fun x y z k => by rw [div_pow]; ring
    have hsum_L : ∀ z ∈ closedBall c r₀, HasSum (fun k : ℕ => L k * (z - c) ^ k) (h_lim z) := by
      intro z hz
      have hzn : ‖z - c‖ ≤ r₀ := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hsumm : Summable (fun k : ℕ => L k * (z - c) ^ k) := by
        refine Summable.of_norm_bounded (g := fun k => C * q ^ k) hsumm_q fun k => ?_
        rw [norm_mul, norm_pow]
        calc ‖L k‖ * ‖z - c‖ ^ k
            ≤ (C / r ^ k) * r₀ ^ k := mul_le_mul (hCL k) (pow_le_pow_left₀ (norm_nonneg _) hzn k)
                (pow_nonneg (norm_nonneg _) k) (div_nonneg hC0 (pow_nonneg hr0.le k))
          _ = C * q ^ k := hdiv_pow C r r₀ k
      exact hsumm.hasSum
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    -- Choose N so tail 2 * ∑_{k ≥ N} C * q ^ k < ε / 2
    have htail_lim : Tendsto (fun N : ℕ => ∑' k : ℕ, C * q ^ (k + N)) atTop (𝓝 0) := by
      have hrew : ∀ N : ℕ, (∑' k : ℕ, C * q ^ (k + N)) = (∑' k : ℕ, C * q ^ k) * q ^ N := by
        intro N
        rw [← tsum_mul_right]
        congr 1; ext k; rw [pow_add]; ring
      simp_rw [hrew]
      have hq_lim : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      simpa using hq_lim.const_mul (∑' k : ℕ, C * q ^ k)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 4) (by linarith)
    have htail_bd : ∑' k : ℕ, C * q ^ (k + N) < ε / 4 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
      · exact h
      · exact tsum_nonneg fun k => mul_nonneg hC0 (pow_nonneg hq0 _)
    -- For each k < N, choose M_k so ‖a (φ m) k - L k‖ * r₀ ^ k < ε / (2 * (N + 1))
    have hfin_ev : ∀ᶠ (m : ℕ) in atTop,
        ∀ k ∈ Finset.range N, ‖a (φ m) k - L k‖ * r₀ ^ k < ε / (2 * ((N : ℝ) + 1)) := by
      rw [Filter.eventually_all_finset]
      intro k _
      have hr₀k : 0 < r₀ ^ k := pow_pos hr₀ k
      have hδ : 0 < ε / (2 * ((N : ℝ) + 1)) / r₀ ^ k := by positivity
      filter_upwards [(hL_lim k).eventually (Metric.ball_mem_nhds (L k) hδ)] with m hm
      rw [dist_eq_norm] at hm
      exact (lt_div_iff₀ hr₀k).mp hm
    filter_upwards [hfin_ev] with m hm
    intro z hz
    have hzn : ‖z - c‖ ≤ r₀ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hzB : z ∈ ball c R := closedBall_subset_ball hr₀R hz
    have hs1 := hseries_m (φ m) z hzB
    have hs2 := hsum_L z hz
    have hdiff_sum : HasSum (fun k : ℕ => (L k - a (φ m) k) * (z - c) ^ k) (h_lim z - h (φ m) z) := by
      convert hs2.sub hs1 using 1
      ext k; ring
    have hterm_bd : ∀ k, ‖(L k - a (φ m) k) * (z - c) ^ k‖ ≤ 2 * (C * q ^ k) := by
      intro k
      rw [norm_mul, norm_pow]
      have h1 : ‖L k - a (φ m) k‖ ≤ 2 * (C / r ^ k) :=
        (norm_sub_le _ _).trans (by linarith [hCL k, hCm (φ m) k])
      calc ‖L k - a (φ m) k‖ * ‖z - c‖ ^ k
          ≤ (2 * (C / r ^ k)) * r₀ ^ k := mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hzn k)
              (pow_nonneg (norm_nonneg _) k) (by positivity)
        _ = 2 * (C * q ^ k) := by
            have := hdiv_pow (2 * C) r r₀ k
            linarith [show (2 * (C / r ^ k)) * r₀ ^ k = (2 * C / r ^ k) * r₀ ^ k by ring,
              show 2 * (C * q ^ k) = (2 * C) * q ^ k by ring]
    have hsumm_diff : Summable (fun k : ℕ => (L k - a (φ m) k) * (z - c) ^ k) :=
      Summable.of_norm_bounded (g := fun k => 2 * (C * q ^ k)) (hsumm_q.mul_left 2) hterm_bd
    rw [dist_eq_norm, ← hdiff_sum.tsum_eq, ← hsumm_diff.sum_add_tsum_nat_add N]
    refine (norm_add_le _ _).trans_lt ?_
    have hhead : ‖∑ k ∈ Finset.range N, (L k - a (φ m) k) * (z - c) ^ k‖ < ε / 2 := by
      calc ‖∑ k ∈ Finset.range N, (L k - a (φ m) k) * (z - c) ^ k‖
          ≤ ∑ k ∈ Finset.range N, ‖(L k - a (φ m) k) * (z - c) ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, ‖a (φ m) k - L k‖ * r₀ ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_pow, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn k) (norm_nonneg _)
        _ ≤ ∑ _k ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) :=
            Finset.sum_le_sum fun k hk => (hm k hk).le
        _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
        _ < ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) := by
            have : 0 < ε / (2 * ((N : ℝ) + 1)) := by positivity
            nlinarith
        _ = ε / 2 := by
            have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hN1]
    have htail : ‖∑' k : ℕ, (L (k + N) - a (φ m) (k + N)) * (z - c) ^ (k + N)‖ < ε / 2 := by
      have hsumm_shift : Summable (fun k : ℕ => 2 * (C * q ^ (k + N))) :=
        (hsumm_q.comp_injective (add_left_injective N)).mul_left 2
      have hnorm_le := norm_tsum_le_tsum_norm (hsumm_diff.comp_injective (add_left_injective N)).norm
      calc ‖∑' k : ℕ, (L (k + N) - a (φ m) (k + N)) * (z - c) ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖(L (k + N) - a (φ m) (k + N)) * (z - c) ^ (k + N)‖ := hnorm_le
        _ ≤ ∑' k : ℕ, 2 * (C * q ^ (k + N)) :=
            Summable.tsum_le_tsum (fun k => hterm_bd (k + N))
              (hsumm_diff.comp_injective (add_left_injective N)).norm hsumm_shift
        _ = 2 * ∑' k : ℕ, C * q ^ (k + N) := tsum_mul_left
        _ < 2 * (ε / 4) := by linarith
        _ = ε / 2 := by ring
    linarith
  -- Deduce TendstoLocallyUniformlyOn on ball c R, analyticity of h_lim, and derivative convergence
  have hloc : TendstoLocallyUniformlyOn (fun m => h (φ m)) h_lim atTop (ball c R) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro Q hQsub hQcomp
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀, hmax⟩ := hQcomp.exists_isMaxOn hQne
        (Continuous.continuousOn (f := fun z : ℂ => ‖z - c‖) (by fun_prop))
      have hr₀R : ‖z₀ - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hQsub hz₀
      let r₀ : ℝ := (‖z₀ - c‖ + R) / 2
      have hr₀pos : 0 < r₀ := by dsimp only [r₀]; linarith [norm_nonneg (z₀ - c)]
      have hr₀lt : r₀ < R := by dsimp only [r₀]; linarith
      have hQball : Q ⊆ closedBall c r₀ := fun z hz => by
        rw [mem_closedBall, dist_eq_norm]
        have hle : ‖z - c‖ ≤ ‖z₀ - c‖ := hmax hz
        dsimp only [r₀]; linarith
      exact (hunif_ball r₀ hr₀pos hr₀lt).mono hQball
  have hlim_diff : DifferentiableOn ℂ h_lim (ball c R) :=
    hloc.differentiableOn (Eventually.of_forall fun m => (hh (φ m)).differentiableOn) isOpen_ball
  have hlim_anal : AnalyticOnNhd ℂ h_lim (ball c R) := hlim_diff.analyticOnNhd isOpen_ball
  have hloc_deriv : TendstoLocallyUniformlyOn (fun m => deriv (h (φ m))) (deriv h_lim) atTop (ball c R) :=
    hloc.deriv (Eventually.of_forall fun m => (hh (φ m)).differentiableOn) isOpen_ball
  refine ⟨φ, h_lim, hφ_mono, hlim_anal, fun Q hQcomp hQsub => ⟨?_, ?_⟩⟩
  · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc Q hQsub hQcomp
  · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc_deriv Q hQsub hQcomp

/-- **Holomorphic-log / Harnack compactness principle on an open disk.**
If `h m` are analytic on `ball c R` (`R > 0`), `(h m c).im = 0`, and `Re (h m)` is locally
uniformly bounded above on `ball c R` (eventually on each subdisk), then along a subsequence
either `Re (h (φ m)) → -∞` uniformly on every compact `Q ⊆ ball c R`, or `h (φ m) → h_lim` and
`deriv (h (φ m)) → deriv h_lim` uniformly on every compact `Q ⊆ ball c R` for an analytic
`h_lim` on `ball c R`. -/
theorem holomorphic_log_compactness {c : ℂ} {R : ℝ} (hR : 0 < R)
    {h : ℕ → ℂ → ℂ} (hh : ∀ m, AnalyticOnNhd ℂ (h m) (ball c R))
    (him : ∀ m, (h m c).im = 0)
    (hub : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∃ M : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ z ∈ ball c ρ, (h m z).re ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball c R →
          ∀ L : ℝ, ∀ᶠ (m : ℕ) in atTop, ∀ z ∈ Q, (h (φ m) z).re ≤ -L) ∨
       (∃ h_lim : ℂ → ℂ, AnalyticOnNhd ℂ h_lim (ball c R) ∧
          ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball c R →
            TendstoUniformlyOn (fun m => h (φ m)) h_lim atTop Q ∧
            TendstoUniformlyOn (fun m => deriv (h (φ m))) (deriv h_lim) atTop Q)) := by
  by_cases hlow : ∃ A : ℝ, ∀ m, -A ≤ (h m c).re
  · -- Case 1: Re (h m c) is bounded below ⇒ locally uniformly bounded via Borel-Carathéodory!
    obtain ⟨A, hA⟩ := hlow
    have hbdd : ∀ r : ℝ, 0 < r → r < R →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∀ z ∈ closedBall c r, ‖h m z‖ ≤ C := by
      intro r hr hrR
      let ρ : ℝ := (r + R) / 2
      have hrρ : r < ρ := by dsimp only [ρ]; linarith
      have hρR : ρ < R := by dsimp only [ρ]; linarith
      have hρ0 : 0 < ρ := hr.trans hrρ
      obtain ⟨M, m₀, hM⟩ := hub ρ hρ0 hρR
      -- Bound for m ≥ m₀ via Borel-Carathéodory on w ↦ h m (c + w) - h m c
      let M₁ : ℝ := max (M + A) 0 + 1
      have hM₁ : 0 < M₁ := by dsimp only [M₁]; linarith [le_max_right (M + A) 0]
      have hcenter_bd : ∀ m ≥ m₀, ‖h m c‖ ≤ max |A| |M| := by
        intro m hm
        have hre_hi : (h m c).re ≤ M := hM m hm c (mem_ball_self hρ0)
        have hre_lo : -A ≤ (h m c).re := hA m
        have hnorm : ‖h m c‖ = |(h m c).re| := by
          rw [Complex.norm_eq_sqrt_sq_add_sq, him m]
          simp [Real.sqrt_sq_eq_abs]
        rw [hnorm, abs_le]
        constructor
        · linarith [neg_abs_le A, le_max_left |A| |M|, le_abs_self A]
        · linarith [le_abs_self M, le_max_right |A| |M|]
      let C_tail : ℝ := max |A| |M| + 2 * M₁ * r / (ρ - r)
      have hC_tail0 : 0 ≤ C_tail := by
        dsimp only [C_tail]
        have : 0 ≤ max |A| |M| := (abs_nonneg A).trans (le_max_left _ _)
        have : 0 < ρ - r := sub_pos.mpr hrρ
        positivity
      have htail : ∀ m ≥ m₀, ∀ z ∈ closedBall c r, ‖h m z‖ ≤ C_tail := by
        intro m hm z hz
        let f : ℂ → ℂ := fun w => h m (c + w) - h m c
        have hf0 : f 0 = 0 := by simp [f]
        have hf_diff : DifferentiableOn ℂ f (ball 0 ρ) := by
          intro w hw
          have hcw : c + w ∈ ball c R := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact (mem_ball_zero_iff.mp hw).trans hρR
          exact (((hh m (c + w) hcw).differentiableAt.comp w
            (differentiableAt_id.const_add c)).sub (differentiableAt_const _)).differentiableWithinAt
        have hf_re : Set.MapsTo f (ball 0 ρ) {w : ℂ | w.re ≤ M₁} := by
          intro w hw
          have hcw : c + w ∈ ball c ρ := by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact mem_ball_zero_iff.mp hw
          show (h m (c + w) - h m c).re ≤ M₁
          rw [Complex.sub_re]
          have h1 := hM m hm (c + w) hcw
          have h2 := hA m
          dsimp only [M₁]
          linarith [le_max_left (M + A) 0]
        have hzc : z - c ∈ ball 0 ρ := by
          rw [mem_ball_zero_iff]
          exact (mem_closedBall_iff_norm.mp hz).trans_lt hrρ
        have hbc := Complex.borelCaratheodory_zero hM₁ hf_diff hf_re hρ0 hzc hf0
        have hzn : ‖z - c‖ ≤ r := mem_closedBall_iff_norm.mp hz
        have hden : 0 < ρ - r := sub_pos.mpr hrρ
        have hden' : 0 < ρ - ‖z - c‖ := by linarith
        have hbc' : ‖h m z - h m c‖ ≤ 2 * M₁ * r / (ρ - r) := by
          have hfz : f (z - c) = h m z - h m c := by simp [f]
          rw [hfz] at hbc
          refine hbc.trans ?_
          have hnum : 2 * M₁ * ‖z - c‖ ≤ 2 * M₁ * r :=
            mul_le_mul_of_nonneg_left hzn (by positivity)
          exact div_le_div₀ (by positivity) hnum hden (by linarith)
        calc ‖h m z‖ = ‖(h m z - h m c) + h m c‖ := by ring_nf
          _ ≤ ‖h m z - h m c‖ + ‖h m c‖ := norm_add_le _ _
          _ ≤ 2 * M₁ * r / (ρ - r) + max |A| |M| := add_le_add hbc' (hcenter_bd m hm)
          _ = C_tail := by dsimp only [C_tail]; ring
      -- Also bound finitely many m < m₀ by compactness of closedBall c r
      have hfin : ∀ m < m₀, ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ z ∈ closedBall c r, ‖h m z‖ ≤ Cm := by
        intro m _
        have hcont : ContinuousOn (fun z => ‖h m z‖) (closedBall c r) :=
          ((hh m).mono (closedBall_subset_ball hrR)).continuousOn.norm
        obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall c r).exists_isMaxOn
          (nonempty_closedBall.mpr hr.le) hcont
        exact ⟨‖h m z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
      choose Cfin hCfin0 hCfin using hfin
      let C_all : ℝ := C_tail + ∑ m ∈ Finset.range m₀, if hm : m < m₀ then Cfin m hm else 0
      have hC_all0 : 0 ≤ C_all := by
        dsimp only [C_all]
        refine add_nonneg hC_tail0 (Finset.sum_nonneg fun m _ => ?_)
        split_ifs with hm
        · exact hCfin0 m hm
        · exact le_rfl
      refine ⟨C_all, hC_all0, fun m z hz => ?_⟩
      by_cases hm : m < m₀
      · have hle : Cfin m hm ≤ ∑ k ∈ Finset.range m₀, if hk : k < m₀ then Cfin k hk else 0 := by
          have hmem : m ∈ Finset.range m₀ := Finset.mem_range.mpr hm
          calc Cfin m hm = (if hk : m < m₀ then Cfin m hk else 0) := by simp [hm]
            _ ≤ _ := Finset.single_le_sum (f := fun k => if hk : k < m₀ then Cfin k hk else 0)
                (fun k _ => by split_ifs with hk; exact hCfin0 k hk; exact le_rfl) hmem
        exact (hCfin m hm z hz).trans (by dsimp only [C_all]; linarith)
      · have hge : m₀ ≤ m := Nat.le_of_not_lt hm
        have hsum0 : 0 ≤ ∑ k ∈ Finset.range m₀, if hk : k < m₀ then Cfin k hk else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs with hk; exact hCfin0 k hk; exact le_rfl
        exact (htail m hge z hz).trans (by dsimp only [C_all]; linarith)
    obtain ⟨φ, h_lim, hφ_mono, hlim_anal, hconv⟩ := tendstoUniformlyOn_of_taylor_bounds hR hh hbdd
    exact ⟨φ, hφ_mono, Or.inr ⟨h_lim, hlim_anal, hconv⟩⟩
  · -- Case 2: Re (h m c) is unbounded below ⇒ extract subsequence → -∞ and apply Harnack!
    push Not at hlow
    have hstep : ∀ (k : ℕ) (n : ℕ), ∃ m > n, (h m c).re < -((k : ℝ)) := by
      intro k n
      let S : ℝ := (k : ℝ) + 1 + ∑ j ∈ Finset.range (n + 1), |(h j c).re|
      obtain ⟨m, hm⟩ := hlow S
      refine ⟨m, ?_, ?_⟩
      · by_contra hle
        push Not at hle
        have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hbd : |(h m c).re| ≤ ∑ j ∈ Finset.range (n + 1), |(h j c).re| :=
          Finset.single_le_sum (f := fun j => |(h j c).re|) (fun j _ => abs_nonneg _) hmem
        have hneg := neg_abs_le (h m c).re
        dsimp only [S] at hm
        linarith [Nat.cast_nonneg (α := ℝ) k]
      · dsimp only [S] at hm
        have hsum : 0 ≤ ∑ j ∈ Finset.range (n + 1), |(h j c).re| :=
          Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith
    choose next hnext_gt hnext_lt using hstep
    let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev => next (k + 1) prev)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => hnext_gt (k + 1) (φ k)
    have hφ_neg : ∀ k, (h (φ k) c).re < -(k : ℝ) := by
      intro k
      cases k with
      | zero => exact hnext_lt 0 0
      | succ k => exact hnext_lt (k + 1) (φ k)
    refine ⟨φ, hφ_mono, Or.inl ?_⟩
    intro Q hQcomp hQsub L
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact Eventually.of_forall fun _ _ hz => hz.elim
    · obtain ⟨z₀, hz₀, hmax⟩ := hQcomp.exists_isMaxOn hQne
        (Continuous.continuousOn (f := fun z : ℂ => ‖z - c‖) (by fun_prop))
      have hr₀R : ‖z₀ - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hQsub hz₀
      let r₀ : ℝ := (‖z₀ - c‖ + R) / 2
      let ρ : ℝ := (r₀ + R) / 2
      have hr₀_lt_ρ : r₀ < ρ := by dsimp only [r₀, ρ]; linarith
      have hρR : ρ < R := by dsimp only [r₀, ρ]; linarith
      have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [norm_nonneg (z₀ - c)]
      have hρ_pos : 0 < ρ := hr₀_pos.trans hr₀_lt_ρ
      let ρ' : ℝ := (ρ + R) / 2
      have hρ_lt_ρ' : ρ < ρ' := by dsimp only [ρ']; linarith
      have hρ'R : ρ' < R := by dsimp only [ρ']; linarith
      have hρ'_pos : 0 < ρ' := hρ_pos.trans hρ_lt_ρ'
      obtain ⟨M, m₀, hM⟩ := hub ρ' hρ'_pos hρ'R
      let c_fac : ℝ := (ρ - r₀) / (ρ + r₀)
      have hc_pos : 0 < c_fac := div_pos (sub_pos.mpr hr₀_lt_ρ) (by linarith)
      obtain ⟨K, hK⟩ := exists_nat_gt (max ((M + L) / c_fac) 0 + |M| + 1)
      filter_upwards [Filter.eventually_ge_atTop (max m₀ K)] with k hk
      have hk_m0 : m₀ ≤ φ k := (le_of_max_le_left hk).trans (hφ_mono.id_le k)
      have hk_K : K ≤ k := le_of_max_le_right hk
      intro z hzQ
      have hzn : ‖z - c‖ ≤ r₀ := by
        have hle : ‖z - c‖ ≤ ‖z₀ - c‖ := hmax hzQ
        dsimp only [r₀]; linarith
      have hz_ball_ρ : z ∈ ball c ρ := by
        rw [mem_ball, dist_eq_norm]
        exact hzn.trans_lt hr₀_lt_ρ
      let u : ℂ → ℝ := fun w => M - (h (φ k) w).re
      have hu_harm : InnerProductSpace.HarmonicContOnCl u (ball c ρ) := by
        have hre_harm : InnerProductSpace.HarmonicOnNhd (fun w => (h (φ k) w).re) (closedBall c ρ) := by
          intro w hw
          have hwB : w ∈ ball c R := closedBall_subset_ball hρR hw
          have hlog := ((hh (φ k) w hwB).cexp).harmonicAt_log_norm
            (Complex.exp_ne_zero _)
          have hfeq : (fun z => Real.log ‖Complex.exp (h (φ k) z)‖) = (fun z => (h (φ k) z).re) := by
            ext z; rw [Complex.norm_exp, Real.log_exp]
          rwa [← hfeq]
        have hu_nhd : InnerProductSpace.HarmonicOnNhd u (closedBall c ρ) := by
          intro w hw
          exact (InnerProductSpace.harmonicAt_const (c := M)).sub (hre_harm w hw)
        exact ⟨hu_nhd.mono ball_subset_closedBall,
          hu_nhd.continuousOn.mono closure_ball_subset_closedBall⟩
      have hu_nonneg : ∀ w ∈ sphere c ρ, 0 ≤ u w := by
        intro w hw
        have hw' : w ∈ ball c ρ' := by
          rw [mem_ball, dist_eq_norm]
          exact (mem_sphere_iff_norm.mp hw).le.trans_lt hρ_lt_ρ'
        dsimp only [u]
        linarith [hM (φ k) hk_m0 w hw']
      have hharn := (harnack_disk u c z ρ hu_harm hu_nonneg hz_ball_ρ).1
      have hratio : c_fac ≤ (ρ - ‖z - c‖) / (ρ + ‖z - c‖) := by
        dsimp only [c_fac]
        rw [div_le_div_iff₀ (by linarith) (by linarith [norm_nonneg (z - c)])]
        nlinarith
      have huc_pos : 0 < u c := by
        dsimp only [u]
        have hk_lt := hφ_neg k
        have hkr : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_K
        linarith [neg_abs_le M, le_max_right ((M + L) / c_fac) 0]
      have huc_big : (M + L) / c_fac < u c := by
        dsimp only [u]
        have hk_lt := hφ_neg k
        have hkr : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_K
        linarith [neg_abs_le M, le_max_left ((M + L) / c_fac) 0]
      have huz : M + L ≤ u z := by
        calc M + L = c_fac * ((M + L) / c_fac) := by field_simp [hc_pos.ne']
          _ ≤ c_fac * u c := mul_le_mul_of_nonneg_left huc_big.le hc_pos.le
          _ ≤ (ρ - ‖z - c‖) / (ρ + ‖z - c‖) * u c := mul_le_mul_of_nonneg_right hratio huc_pos.le
          _ ≤ u z := hharn
      dsimp only [u] at huz
      linarith

/-! ### 4. Polynomial zero factorization in a disk -/

/-- Monic polynomial product over a list of roots. -/
def monicFromRoots (roots : List ℂ) : Polynomial ℂ :=
  (roots.map fun a => Polynomial.X - Polynomial.C a).prod

lemma monicFromRoots_monic (roots : List ℂ) : (monicFromRoots roots).Monic := by
  induction roots with
  | nil => simp [monicFromRoots]
  | cons a l ih =>
    simpa [monicFromRoots] using (monic_X_sub_C a).mul ih

lemma monicFromRoots_natDegree (roots : List ℂ) : (monicFromRoots roots).natDegree = roots.length := by
  induction roots with
  | nil => simp [monicFromRoots]
  | cons a l ih =>
    change ((Polynomial.X - Polynomial.C a) * monicFromRoots l).natDegree = l.length + 1
    rw [(monic_X_sub_C a).natDegree_mul (monicFromRoots_monic l), natDegree_X_sub_C, ih]
    omega

lemma monicFromRoots_eval (roots : List ℂ) (z : ℂ) :
    (monicFromRoots roots).eval z = (roots.map fun a => z - a).prod := by
  induction roots with
  | nil => simp [monicFromRoots]
  | cons a l ih =>
    change ((Polynomial.X - Polynomial.C a) * monicFromRoots l).eval z =
      (z - a) * (l.map fun a => z - a).prod
    rw [eval_mul, eval_sub, eval_X, eval_C, ih]

/-- Subsequential zero factorization of polynomials with at most `q₀` zeros in `ball c R`. -/
theorem poly_factor_zeros_in_ball {c : ℂ} {R : ℝ} (hR : 0 < R) {q₀ : ℕ}
    {f : ℕ → Polynomial ℂ} (hne : ∀ m, f m ≠ 0)
    (hcnt : ∀ m, rootCountInBall (f m) c R ≤ q₀) :
    ∃ (φ : ℕ → ℕ) (q : ℕ) (Z g : ℕ → Polynomial ℂ) (Z_lim : Polynomial ℂ),
      StrictMono φ ∧ q ≤ q₀ ∧
      Z_lim.Monic ∧ Z_lim.natDegree = q ∧
      (∀ z : ℂ, Z_lim.eval z = 0 → ‖z - c‖ ≤ R) ∧
      (∀ m, (Z m).Monic ∧ (Z m).natDegree = q ∧
        (∀ z : ℂ, (Z m).eval z = 0 → ‖z - c‖ < R) ∧
        (∀ z ∈ ball c R, ‖(Z m).eval z‖ ≤ (2 * R) ^ q) ∧
        f (φ m) = Z m * g m ∧
        (∀ z ∈ ball c R, (g m).eval z ≠ 0)) ∧
      (∀ Q : Set ℂ, IsCompact Q →
        TendstoUniformlyOn (fun m z => (Z m).eval z) (fun z => Z_lim.eval z) atTop Q ∧
        TendstoUniformlyOn (fun m z => (Z m).derivative.eval z)
          (fun z => Z_lim.derivative.eval z) atTop Q) := by
  -- Step 1: Pigeonhole on root count `rootCountInBall (f m) c R ∈ Fin (q₀ + 1)`
  obtain ⟨q_fin, hqinf⟩ := Finite.exists_infinite_fiber
    (fun m : ℕ => (⟨rootCountInBall (f m) c R, Nat.lt_succ_of_le (hcnt m)⟩ : Fin (q₀ + 1)))
  let q : ℕ := q_fin.val
  have hqq₀ : q ≤ q₀ := Nat.lt_succ_iff.mp q_fin.isLt
  have hqinf' : {m : ℕ | rootCountInBall (f m) c R = q}.Infinite := by
    refine (Set.infinite_coe_iff.mp hqinf).mono fun m hm => ?_
    exact congrArg Fin.val hm
  have hstep_q : ∀ N : ℕ, ∃ m > N, rootCountInBall (f m) c R = q := fun N => by
    obtain ⟨m, hm, hgt⟩ := hqinf'.exists_gt N
    exact ⟨m, hgt, hm⟩
  choose next_q hnext_q_gt hnext_q_eq using hstep_q
  let ψ : ℕ → ℕ := Nat.rec (next_q 0) (fun _ prev => next_q prev)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => hnext_q_gt (ψ k)
  have hψ_eq : ∀ m, rootCountInBall (f (ψ m)) c R = q := by
    intro m
    cases m with
    | zero => exact hnext_q_eq 0
    | succ m => exact hnext_q_eq (ψ m)
  -- Step 2: For each m, list the q roots of f (ψ m) in ball c R as a function Fin q → ℂ
  have hex_vec : ∀ m, ∃ v : Fin q → ℂ,
      (∀ i, ‖v i - c‖ < R) ∧
      ∃ g : Polynomial ℂ, f (ψ m) = monicFromRoots (List.ofFn v) * g ∧
        ∀ z ∈ ball c R, g.eval z ≠ 0 := by
    intro m
    open Classical in
    let rts := (f (ψ m)).roots
    let inR := rts.filter (fun z : ℂ => ‖z - c‖ < R)
    let outR := rts.filter (fun z : ℂ => ¬ ‖z - c‖ < R)
    have hcard : inR.card = q := by simpa [rootCountInBall, inR, rts] using hψ_eq m
    have hsplit_ms : rts = inR + outR := (Multiset.filter_add_not (fun z : ℂ => ‖z - c‖ < R) rts).symm
    obtain ⟨l, hl⟩ := Quotient.exists_rep inR
    have hl' : (l : Multiset ℂ) = inR := hl
    have hlen : l.length = q := by simpa [← hl'] using hcard
    let v : Fin q → ℂ := fun i => l.get ⟨i.val, i.isLt.trans_eq hlen.symm⟩
    have hofFn : List.ofFn v = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp [v]
    have hv_in : ∀ i : Fin q, ‖v i - c‖ < R := by
      intro i
      have hmem : v i ∈ inR := by
        rw [← hl', Multiset.mem_coe]
        exact List.get_mem l ⟨i.val, i.isLt.trans_eq hlen.symm⟩
      exact (Multiset.mem_filter.mp hmem).2
    let g : Polynomial ℂ := Polynomial.C (f (ψ m)).leadingCoeff * (outR.map (X - C ·)).prod
    have hfac : f (ψ m) = monicFromRoots (List.ofFn v) * g := by
      have hsp := (IsAlgClosed.splits (f (ψ m))).eq_prod_roots
      rw [hsp, show (f (ψ m)).roots = inR + outR from hsplit_ms, Multiset.map_add,
        Multiset.prod_add, hofFn, ← hl']
      dsimp only [monicFromRoots, g]
      rw [Multiset.map_coe, Multiset.prod_coe]
      ring
    have hg_ne : ∀ z ∈ ball c R, g.eval z ≠ 0 := by
      intro z hz
      have hlc : (f (ψ m)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hne (ψ m))
      dsimp only [g]
      rw [eval_mul, eval_C, eval_multiset_prod]
      apply mul_ne_zero hlc
      intro h0
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
      obtain ⟨p_fac, hp_mem, hp_eval⟩ := h0
      rw [Multiset.mem_map] at hp_mem
      obtain ⟨w, hw_mem, rfl⟩ := hp_mem
      have hzw : z = w := by
        simp only [eval_sub, eval_X, eval_C] at hp_eval
        exact sub_eq_zero.mp hp_eval
      have hw_out : ¬ ‖w - c‖ < R := (Multiset.mem_filter.mp hw_mem).2
      have hz_in : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      exact hw_out (hzw ▸ hz_in)
    exact ⟨v, hv_in, g, hfac, hg_ne⟩
  choose v hv_in g₀ hg₀_fac hg₀_ne using hex_vec
  -- Step 3: Extract convergent subsequence of vectors v m ∈ (closedBall c R)^q
  have hcomp_prod : IsCompact (Set.pi Set.univ fun _ : Fin q => closedBall c R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall c R
  have hv_mem : ∀ m, v m ∈ Set.pi Set.univ fun _ : Fin q => closedBall c R := fun m i _ => by
    rw [mem_closedBall, dist_eq_norm]
    exact (hv_in m i).le
  obtain ⟨v_lim, hv_lim_mem, τ, hτ_mono, hv_tendsto⟩ := hcomp_prod.tendsto_subseq hv_mem
  let φ : ℕ → ℕ := ψ ∘ τ
  let Z : ℕ → Polynomial ℂ := fun m => monicFromRoots (List.ofFn (v (τ m)))
  let g : ℕ → Polynomial ℂ := fun m => g₀ (τ m)
  let Z_lim : Polynomial ℂ := monicFromRoots (List.ofFn v_lim)
  refine ⟨φ, q, Z, g, Z_lim, hψ_mono.comp hτ_mono, hqq₀,
    monicFromRoots_monic _, by simp [Z_lim, monicFromRoots_natDegree], ?_, ?_, ?_⟩
  · intro z hz
    rw [monicFromRoots_eval, List.prod_eq_zero_iff] at hz
    rw [List.mem_map] at hz
    obtain ⟨w, hw, hzw⟩ := hz
    rw [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    have heq : z = v_lim i := sub_eq_zero.mp hzw
    rw [heq]
    exact mem_closedBall_iff_norm.mp (hv_lim_mem i trivial)
  · intro m
    refine ⟨monicFromRoots_monic _, by simp [Z, monicFromRoots_natDegree], ?_, ?_,
      hg₀_fac (τ m), hg₀_ne (τ m)⟩
    · intro z hz
      rw [monicFromRoots_eval, List.prod_eq_zero_iff, List.mem_map] at hz
      obtain ⟨w, hw, hzw⟩ := hz
      rw [List.mem_ofFn] at hw
      obtain ⟨i, rfl⟩ := hw
      rw [sub_eq_zero.mp hzw]
      exact hv_in (τ m) i
    · intro z hz
      rw [monicFromRoots_eval]
      have hnorm_prod : ∀ l : List ℂ, (∀ w ∈ l, ‖z - w‖ ≤ 2 * R) →
          ‖(l.map fun w => z - w).prod‖ ≤ (2 * R) ^ l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
          exact mul_le_mul (hl w List.mem_cons_self)
            (ih fun u hu => hl u (List.mem_cons_of_mem w hu))
            (norm_nonneg _) (by positivity)
      simpa [List.length_ofFn] using hnorm_prod (List.ofFn (v (τ m))) fun w hw => by
        rw [List.mem_ofFn] at hw
        obtain ⟨i, rfl⟩ := hw
        have hz1 : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
        have hw1 : ‖v (τ m) i - c‖ < R := hv_in (τ m) i
        calc ‖z - v (τ m) i‖ = ‖(z - c) - (v (τ m) i - c)‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖v (τ m) i - c‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith
  · -- Uniform convergence of Z m and (Z m).derivative on any compact Q
    -- Since Z m = ∏ i, (X - C (v (τ m) i)), each coefficient converges, hence polynomial and derivative
    -- converge uniformly on every bounded set!
    intro Q hQcomp
    -- Bound ‖z‖ ≤ B_Q on Q
    obtain ⟨B_Q, hBQ⟩ := hQcomp.isBounded.subset_closedBall (0 : ℂ)
    let B : ℝ := max B_Q 1
    have hB0 : 0 ≤ B := by positivity
    -- Show coefficientwise convergence Z m → Z_lim (for k ≤ q; 0 above q)
    have hcoeff_tendsto : ∀ k : ℕ, Tendsto (fun m => (Z m).coeff k) atTop (𝓝 (Z_lim.coeff k)) := by
      -- Induct on prefix of Fin q? Even simpler: prove for any list of convergent sequences!
      have hprod_coeff : ∀ (n : ℕ) (u : ℕ → Fin n → ℂ) (u₀ : Fin n → ℂ),
          (∀ i, Tendsto (fun m => u m i) atTop (𝓝 (u₀ i))) →
          ∀ k, Tendsto (fun m => (monicFromRoots (List.ofFn (u m))).coeff k) atTop
            (𝓝 ((monicFromRoots (List.ofFn u₀)).coeff k)) := by
        intro n
        induction n with
        | zero =>
          intro u u₀ _ k
          simp [monicFromRoots]
        | succ n ih =>
          intro u u₀ hu k
          have hcons : ∀ w : Fin (n + 1) → ℂ,
              monicFromRoots (List.ofFn w) =
                (Polynomial.X - Polynomial.C (w 0)) * monicFromRoots (List.ofFn (fun i : Fin n => w i.succ)) := by
            intro w
            simp [monicFromRoots, List.ofFn_succ]
          simp_rw [hcons]
          have hih := ih (fun m i => u m i.succ) (fun i => u₀ i.succ) (fun i => hu i.succ)
          have hmul_coeff : ∀ (a : ℂ) (P : Polynomial ℂ),
              ((Polynomial.X - Polynomial.C a) * P).coeff k =
                (if k = 0 then 0 else P.coeff (k - 1)) - a * P.coeff k := by
            intro a P
            rw [sub_mul, coeff_sub, coeff_C_mul]
            cases k with
            | zero => simp
            | succ j => simp
          simp_rw [hmul_coeff]
          cases k with
          | zero =>
            simp only [↓reduceIte, zero_sub]
            exact ((hu 0).mul (hih 0)).neg
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact (hih j).sub ((hu 0).mul (hih (j + 1)))
      exact hprod_coeff q (fun m => v (τ m)) v_lim (fun i => (tendsto_pi_nhds.mp hv_tendsto) i)
    -- Uniform convergence of polynomials of bounded degree ≤ q from coefficientwise convergence!
    have hunif_poly : ∀ (P : ℕ → Polynomial ℂ) (P₀ : Polynomial ℂ) (d : ℕ),
        (∀ m, (P m).natDegree ≤ d) → P₀.natDegree ≤ d →
        (∀ k, Tendsto (fun m => (P m).coeff k) atTop (𝓝 (P₀.coeff k))) →
        TendstoUniformlyOn (fun m z => (P m).eval z) (fun z => P₀.eval z) atTop Q := by
      intro P P₀ d hPd hP₀d hPlim
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hfin : ∀ᶠ (m : ℕ) in atTop,
          ∀ k ∈ Finset.range (d + 1), ‖(P m).coeff k - P₀.coeff k‖ * B ^ k < ε / ((d : ℝ) + 1) := by
        rw [Filter.eventually_all_finset]
        intro k _
        have hBk : 0 < B ^ k := pow_pos (by dsimp only [B]; positivity) k
        have hδ : 0 < ε / ((d : ℝ) + 1) / B ^ k := by positivity
        filter_upwards [(hPlim k).eventually (Metric.ball_mem_nhds (P₀.coeff k) hδ)] with m hm
        rw [dist_eq_norm] at hm
        exact (lt_div_iff₀ hBk).mp hm
      filter_upwards [hfin] with m hm z hz
      have hzn : ‖z‖ ≤ B := (mem_closedBall_zero_iff.mp (hBQ hz)).trans (le_max_left _ _)
      have hsum_eq : P₀.eval z - (P m).eval z =
          ∑ k ∈ Finset.range (d + 1), (P₀.coeff k - (P m).coeff k) * z ^ k := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP₀d),
          eval_eq_sum_range' (Nat.lt_succ_of_le (hPd m)), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [dist_eq_norm, hsum_eq]
      calc ‖∑ k ∈ Finset.range (d + 1), (P₀.coeff k - (P m).coeff k) * z ^ k‖
          ≤ ∑ k ∈ Finset.range (d + 1), ‖(P₀.coeff k - (P m).coeff k) * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (d + 1), ‖(P m).coeff k - P₀.coeff k‖ * B ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_pow, norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn k) (norm_nonneg _)
        _ < ∑ _k ∈ Finset.range (d + 1), (ε / ((d : ℝ) + 1)) := by
            apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero d))
            intro k hk; exact hm k hk
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hd1]
    constructor
    · exact hunif_poly Z Z_lim q
        (fun m => by simp [Z, monicFromRoots_natDegree])
        (by simp [Z_lim, monicFromRoots_natDegree])
        hcoeff_tendsto
    · exact hunif_poly (fun m => (Z m).derivative) Z_lim.derivative q
        (fun m => (Polynomial.natDegree_derivative_le (Z m)).trans (by simp [Z, monicFromRoots_natDegree]))
        ((Polynomial.natDegree_derivative_le Z_lim).trans (by simp [Z_lim, monicFromRoots_natDegree]))
        (fun k => by
          simp only [coeff_derivative]
          exact (hcoeff_tendsto (k + 1)).mul_const ((k : ℂ) + 1))

end SpechtDisk
