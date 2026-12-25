module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.BochnerODE
public import SpechtDisk.HermiteOsc

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

/-!
# Real-Center Zero Localization for Sparse Hermite Perturbations (Section 3)

Proves:
- **Lemma 3.2 (`lem_3_2_hermite_proj`)**: Local spectral isolation for Hermite sums,
- **Lemma 3.3 (`lem_3_3_single_mode`)**: Single-mode deletion on shrinking concentric disks,
- **Theorem 1.4 (`thm_1_4_hermite_local_proved`)**: Real-center zero localization for sparse
  Hermite perturbations,
- **Corollary 1.5 (`cor_1_5_real_zero_proved`)**: Localization around real zeros.
-/

noncomputable section

open Polynomial Metric Filter Complex Finset
open scoped Topology ComplexConjugate

namespace SpechtDisk

/-! ### 1. Helper lemmas on real-coefficient polynomials and root counts -/

lemma eval_map_conj (p : Polynomial ℝ) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (conj z) = conj ((p.map (algebraMap ℝ ℂ)).eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r; simp
  rw [hcomp]

lemma norm_C_mul_eval_map_conj (a : ℂ) (p : Polynomial ℝ) (z : ℂ) :
    ‖(Polynomial.C a * p.map (algebraMap ℝ ℂ)).eval (conj z)‖ =
      ‖(Polynomial.C a * p.map (algebraMap ℝ ℂ)).eval z‖ := by
  simp only [eval_mul, eval_C, norm_mul, eval_map_conj, Complex.norm_conj]

lemma rootCountInBall_C_mul {c : ℂ} {R : ℝ} {a : ℂ} (ha : a ≠ 0) (p : Polynomial ℂ) :
    rootCountInBall (Polynomial.C a * p) c R = rootCountInBall p c R := by
  unfold rootCountInBall
  rw [Polynomial.roots_C_mul p ha]

lemma rootCountInBall_mono {p : Polynomial ℂ} {c : ℂ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    rootCountInBall p c r₁ ≤ rootCountInBall p c r₂ := by
  unfold rootCountInBall
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro z
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h1.trans_le hr)).elim
  · exact Nat.zero_le _
  · exact le_rfl

lemma rootCountInClosedBall_le_rootCountInBall {p : Polynomial ℂ} {c : ℂ} {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) :
    rootCountInClosedBall p c r₁ ≤ rootCountInBall p c r₂ := by
  unfold rootCountInClosedBall rootCountInBall
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro z
  simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h1.trans_lt hr)).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-! ### 2. Lemma 3.2: Local spectral isolation for Hermite sums -/

lemma bochnerOpC_phiHerm (ℓ : ℕ) :
    bochnerOpC 1 (-2 * Polynomial.X) (phiHermC ℓ) =
      -(Polynomial.C ((2 * (ℓ : ℝ) : ℝ) : ℂ) * phiHermC ℓ) := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (phiHerm_ode ℓ)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_ofNat,
    Polynomial.map_X, Polynomial.map_C] at h
  unfold bochnerOpC phiHermC
  rw [Polynomial.map_one, one_mul, Polynomial.derivative_map, Polynomial.derivative_map]
  simpa using h

theorem lem_3_2_hermite_proj {Q : Set ℂ} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Finset ℕ) (b : ℕ → ℂ) (m : ℕ),
        S.card ≤ M → (∀ ℓ ∈ S, ℓ ≤ m) →
        ∀ ℓ ∈ S, ∀ z ∈ Q, ∀ B_f : ℝ, 0 ≤ B_f →
          (∀ w ∈ closedBall z ε, ‖(∑ q ∈ S, Polynomial.C (b q) * phiHermC q).eval w‖ ≤ B_f) →
          ‖(Polynomial.C (b ℓ) * phiHermC ℓ).eval z‖ ≤ C * (1 + (m : ℝ)) ^ (M - 1) * B_f := by
  obtain ⟨C₀, hC₀, hspec⟩ := spectral_projector_cauchy_bound 1 (-2 * Polynomial.X) hQ hε M
    (c_gap := 2) (by norm_num)
  refine ⟨C₀ * (2 : ℝ) ^ (M - 1), by positivity, fun S b m hcard hle ℓ hℓ z hz B_f hBf hbound => ?_⟩
  have h := hspec S phiHerm (fun q => 2 * (q : ℝ)) b (2 * (m : ℝ)) hcard (by positivity)
    (fun q _ => bochnerOpC_phiHerm q)
    (fun q hq => ⟨by positivity, by
      have hqm : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle q hq
      linarith⟩)
    (fun q₁ _ q₂ _ hne => by
      have h1 : (1 : ℝ) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have heq : 2 * (q₁ : ℝ) - 2 * (q₂ : ℝ) = 2 * ((q₁ : ℝ) - (q₂ : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith)
    ℓ hℓ z hz B_f hBf hbound
  have h12 : (1 + 2 * (m : ℝ)) ^ (M - 1) ≤ (2 : ℝ) ^ (M - 1) * (1 + (m : ℝ)) ^ (M - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) (M - 1)
  calc ‖(Polynomial.C (b ℓ) * phiHermC ℓ).eval z‖
      ≤ C₀ * (1 + 2 * (m : ℝ)) ^ (M - 1) * B_f := h
    _ ≤ C₀ * ((2 : ℝ) ^ (M - 1) * (1 + (m : ℝ)) ^ (M - 1)) * B_f := by gcongr
    _ = C₀ * (2 : ℝ) ^ (M - 1) * (1 + (m : ℝ)) ^ (M - 1) * B_f := by ring

/-! ### 3. Polynomial / exponential growth helper -/

lemma tendsto_poly_mul_exp_neg {α : ℝ} (hα : 0 < α) (d : ℕ) :
    Tendsto (fun K : ℝ => (1 + K ^ 2) ^ d * Real.exp (-(α * K))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun K : ℝ => (α * K) ^ (2 * d) * Real.exp (-(α * K))) atTop (𝓝 0) := by
    have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * d)
    exact hbase.comp (tendsto_id.const_mul_atTop hα)
  have hconst : Tendsto (fun K : ℝ => ((2 / α ^ 2) ^ d) * ((α * K) ^ (2 * d) * Real.exp (-(α * K))))
      atTop (𝓝 0) := by
    simpa using h1.const_mul ((2 / α ^ 2) ^ d)
  refine squeeze_zero' (Eventually.of_forall fun K => by positivity) ?_ hconst
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with K hK
  have h1K : 1 + K ^ 2 ≤ 2 * K ^ 2 := by nlinarith
  have hpow : (1 + K ^ 2) ^ d ≤ (2 / α ^ 2) ^ d * (α * K) ^ (2 * d) := by
    calc (1 + K ^ 2) ^ d ≤ (2 * K ^ 2) ^ d := pow_le_pow_left₀ (by positivity) h1K d
      _ = (2 / α ^ 2 * (α * K) ^ 2) ^ d := by congr 1; field_simp [hα.ne']
      _ = (2 / α ^ 2) ^ d * ((α * K) ^ 2) ^ d := mul_pow _ _ d
      _ = (2 / α ^ 2) ^ d * (α * K) ^ (2 * d) := by rw [← pow_mul]
  calc (1 + K ^ 2) ^ d * Real.exp (-(α * K))
      ≤ ((2 / α ^ 2) ^ d * (α * K) ^ (2 * d)) * Real.exp (-(α * K)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 / α ^ 2) ^ d * ((α * K) ^ (2 * d) * Real.exp (-(α * K))) := by ring

lemma tendsto_log_poly_div (d : ℕ) :
    Tendsto (fun K : ℝ => Real.log ((1 + K ^ 2) ^ d) / K) atTop (𝓝 0) := by
  have hlog_sq : Tendsto (fun K : ℝ => Real.log (2 * K ^ 2) / K) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => Real.log 2 / K) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun K : ℝ => 2 * (Real.log K / K)) atTop (𝓝 0) := by
      have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at hlog
      simpa using hlog.const_mul 2
    have hsum : Tendsto (fun K : ℝ => Real.log 2 / K + 2 * (Real.log K / K)) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
    rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hK.ne'), Real.log_pow]
    push_cast
    ring
  refine squeeze_zero' ?_ ?_ (by simpa using hlog_sq.const_mul (d : ℝ))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with K hK
    have h1 : 1 ≤ (1 + K ^ 2) ^ d := one_le_pow₀ (by nlinarith)
    exact div_nonneg (Real.log_nonneg h1) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with K hK
    rw [Real.log_pow]
    have hle : Real.log (1 + K ^ 2) ≤ Real.log (2 * K ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hdiv : Real.log (1 + K ^ 2) / K ≤ Real.log (2 * K ^ 2) / K :=
      div_le_div_of_nonneg_right hle (by linarith)
    calc (d : ℝ) * Real.log (1 + K ^ 2) / K
        = (d : ℝ) * (Real.log (1 + K ^ 2) / K) := by ring
      _ ≤ (d : ℝ) * (Real.log (2 * K ^ 2) / K) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg d)

/-! ### 4. Lemma 3.3: Single-mode deletion on shrinking concentric disks -/

/-- **Lemma 3.3 (Single-mode deletion).**
For fixed `x ∈ ℝ`, `0 < R' < R`, `M ≥ 1`, `q ≥ 0`, let `f_i = ∑_{ℓ ∈ S_i} b_{i,ℓ} φ_ℓ` be a
sequence of nonzero Hermite sums with `|S_i| ≤ M`, `m_i = max S_i → ∞`, and at most `q` zeros in
`ball x R`. Along a subsequence, deleting the top term leaves at most `q` zeros in `ball x R'`
for all sufficiently large `i`. -/
theorem lem_3_3_single_mode {x R R' : ℝ} (hR' : 0 < R') (hRR' : R' < R)
    {M q : ℕ} (hM : 1 ≤ M)
    {S : ℕ → Finset ℕ} (hSne : ∀ i, (S i).Nonempty) (hScard : ∀ i, (S i).card ≤ M)
    {b : ℕ → ℕ → ℂ}
    (hmax_lim : Tendsto (fun i => (S i).max' (hSne i)) atTop atTop)
    (hf_ne : ∀ i, (∑ ℓ ∈ S i, Polynomial.C (b i ℓ) * phiHermC ℓ) ≠ 0)
    (hf_cnt : ∀ i, rootCountInBall (∑ ℓ ∈ S i, Polynomial.C (b i ℓ) * phiHermC ℓ) (x : ℂ) R ≤ q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᶠ (i : ℕ) in atTop,
        let m := (S (φ i)).max' (hSne (φ i))
        rootCountInBall
          ((∑ ℓ ∈ S (φ i), Polynomial.C (b (φ i) ℓ) * phiHermC ℓ) -
            Polynomial.C (b (φ i) m) * phiHermC m) (x : ℂ) R' ≤ q := by
  have hR : 0 < R := hR'.trans hRR'
  -- Rescale coefficients by W_i = max_{ℓ ∈ S i} ‖b i ℓ‖ > 0
  have hW_pos : ∀ i, ∃ ℓ₀ ∈ S i, 0 < ‖b i ℓ₀‖ ∧ ∀ ℓ ∈ S i, ‖b i ℓ‖ ≤ ‖b i ℓ₀‖ := by
    intro i
    obtain ⟨ℓ₀, hℓ₀, hmax⟩ := Finset.exists_max_image (S i) (fun ℓ => ‖b i ℓ‖) (hSne i)
    have hpos : 0 < ‖b i ℓ₀‖ := by
      by_contra hle
      push Not at hle
      have h0 : ∀ ℓ ∈ S i, b i ℓ = 0 := fun ℓ hℓ =>
        norm_eq_zero.mp (le_antisymm ((hmax ℓ hℓ).trans hle) (norm_nonneg _))
      apply hf_ne i
      exact Finset.sum_eq_zero fun ℓ hℓ => by simp [h0 ℓ hℓ]
    exact ⟨ℓ₀, hℓ₀, hpos, hmax⟩
  choose ℓ_unit hℓ_unit_mem hW_gt hW_max using hW_pos
  let W : ℕ → ℝ := fun i => ‖b i (ℓ_unit i)‖
  let b' : ℕ → ℕ → ℂ := fun i ℓ => b i ℓ / (W i : ℂ)
  let f : ℕ → Polynomial ℂ := fun i => ∑ ℓ ∈ S i, Polynomial.C (b' i ℓ) * phiHermC ℓ
  have hf_scaled : ∀ i, f i = Polynomial.C ((W i : ℂ)⁻¹) *
      (∑ ℓ ∈ S i, Polynomial.C (b i ℓ) * phiHermC ℓ) := by
    intro i
    dsimp only [f, b']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
  have hf_ne' : ∀ i, f i ≠ 0 := by
    intro i
    rw [hf_scaled i]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hW_gt i).ne')))
      (hf_ne i)
  have hf_cnt' : ∀ i, rootCountInBall (f i) (x : ℂ) R ≤ q := by
    intro i
    rw [hf_scaled i, rootCountInBall_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hW_gt i).ne'))]
    exact hf_cnt i
  have hb'_le1 : ∀ i, ∀ ℓ ∈ S i, ‖b' i ℓ‖ ≤ 1 := by
    intro i ℓ hℓ
    dsimp only [b', W]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW_gt i)]
    exact (div_le_one (hW_gt i)).mpr (hW_max i ℓ hℓ)
  have hb'_unit : ∀ i, ‖b' i (ℓ_unit i)‖ = 1 := by
    intro i
    dsimp only [b', W]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW_gt i)]
    exact div_self (hW_gt i).ne'
  -- Step 1: Factor zeros of f i in ball x R
  obtain ⟨φ₁, q', Z, g, Z_lim, hφ₁_mono, hq'q, hZlim_monic, hZlim_deg, hZlim_roots, hZg, hZ_unif⟩ :=
    poly_factor_zeros_in_ball hR hf_ne' hf_cnt'
  let E : Finset ℂ := Z_lim.roots.toFinset
  have hE_iff : ∀ z : ℂ, z ∈ E ↔ Z_lim.eval z = 0 := fun z => by
    simp only [E, Multiset.mem_toFinset, Polynomial.mem_roots hZlim_monic.ne_zero, Polynomial.IsRoot]
  -- Define K i := kHerm (m (φ₁ i)) → ∞
  let mseq : ℕ → ℕ := fun i => (S (φ₁ i)).max' (hSne (φ₁ i))
  have hmseq_lim : Tendsto mseq atTop atTop := hmax_lim.comp hφ₁_mono.tendsto_atTop
  let K : ℕ → ℝ := fun i => kHerm (mseq i)
  have hK_lim : Tendsto K atTop atTop := tendsto_kHerm.comp hmseq_lim
  have hK_pos : ∀ i, 0 < K i := fun i => kHerm_pos (mseq i)
  have hK_ge1 : ∀ i, 1 ≤ K i := fun i => one_le_kHerm (mseq i)
  -- Holomorphic log of g i on ball x R, divided by K i
  have hex_h : ∀ i, ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (x : ℂ) R) ∧
      (∀ z ∈ ball (x : ℂ) R, (h z).re = Real.log ‖(g i).eval z‖ / K i) ∧
      (h (x : ℂ)).im = 0 := by
    intro i
    have hg_anal : AnalyticOnNhd ℂ (fun z => (g i).eval z) (ball (x : ℂ) R) :=
      (g i).differentiable.differentiableOn.analyticOnNhd isOpen_ball
    obtain ⟨h₀, hh₀_anal, hh₀_re, hh₀_im, _⟩ :=
      exists_analyticOnNhd_re_eq_log_norm_of_ball hR hg_anal (hZg i).2.2.2.2.2
    refine ⟨fun z => h₀ z / (K i : ℂ), fun z hz => (hh₀_anal z hz).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr (hK_pos i).ne'), fun z hz => ?_, ?_⟩
    · dsimp only
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hh₀_re z hz, div_eq_mul_inv]
    · dsimp only
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hh₀_im, mul_zero, zero_mul, add_zero]
  choose h hh_anal hh_re hh_im using hex_h
  -- Verify uniform upper bound on every ball x ρ (0 < ρ < R)
  have hh_ub : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∃ M_ub : ℝ, ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ z ∈ ball (x : ℂ) ρ, (h i z).re ≤ M_ub := by
    intro ρ hρ hρR
    obtain ⟨ρ₁, hρρ₁, hρ₁R, hρ₁_avoid⟩ := exists_circle_disjoint_finset (x : ℂ) hρR E
    have hρ₁_pos : 0 < ρ₁ := hρ.trans hρρ₁
    -- On sphere x ρ₁, ‖Z_lim z‖ ≥ η > 0
    have hZlim_ne : ∀ z ∈ sphere (x : ℂ) ρ₁, Z_lim.eval z ≠ 0 := fun z hz h0 =>
      hρ₁_avoid z ((hE_iff z).mpr h0) (mem_sphere_iff_norm.mp hz)
    obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere (x : ℂ) ρ₁).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hρ₁_pos.le) (Polynomial.continuous Z_lim).norm.continuousOn
    let η : ℝ := ‖Z_lim.eval z_min‖ / 2
    have hη_pos : 0 < η := half_pos (norm_pos_iff.mpr (hZlim_ne z_min hz_min))
    have hZ_unif_sph := (hZ_unif (sphere (x : ℂ) ρ₁) (isCompact_sphere _ _)).1
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hZ_unif_sph η hη_pos)
    -- Upper bound on f (φ₁ i) on sphere x ρ₁ via lem_3_1_upper
    let ρ_abs : ℝ := |x| + R + 1
    have hρ_abs : 0 < ρ_abs := by dsimp only [ρ_abs]; positivity
    obtain ⟨C_osc, hC_osc, hosc⟩ := lem_3_1_upper hρ_abs
    let C_tot : ℝ := (M : ℝ) * C_osc / η
    have hC_tot : 0 < C_tot := by positivity
    refine ⟨ρ₁ + |Real.log C_tot|, i₀, fun i hi z hz => ?_⟩
    -- On sphere x ρ₁, ‖g i w‖ ≤ C_tot * exp(K i * ρ₁)
    have hg_sph : ∀ w ∈ sphere (x : ℂ) ρ₁, ‖(g i).eval w‖ ≤ C_tot * Real.exp (K i * ρ₁) := by
      intro w hw
      have hZw : η ≤ ‖(Z i).eval w‖ := by
        have h1 : ‖Z_lim.eval w - (Z i).eval w‖ < η := by simpa [dist_eq_norm] using hi₀ i hi w hw
        have h2 : 2 * η ≤ ‖Z_lim.eval w‖ := by
          have hminw : ‖Z_lim.eval z_min‖ ≤ ‖Z_lim.eval w‖ := hmin hw
          dsimp only [η]; linarith
        have htri := norm_sub_norm_le (Z_lim.eval w) ((Z i).eval w)
        linarith
      have hwnorm : ‖w‖ ≤ ρ_abs := by
        have hw1 : ‖w - (x : ℂ)‖ = ρ₁ := mem_sphere_iff_norm.mp hw
        calc ‖w‖ = ‖(w - (x : ℂ)) + (x : ℂ)‖ := by ring_nf
          _ ≤ ‖w - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
          _ = ρ₁ + |x| := by rw [hw1, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ρ_abs := by dsimp only [ρ_abs]; linarith
      have hwim : |w.im| ≤ ρ₁ := by
        have hw1 : ‖w - (x : ℂ)‖ = ρ₁ := mem_sphere_iff_norm.mp hw
        have him_eq : (w - (x : ℂ)).im = w.im := by simp
        rw [← him_eq]
        exact (Complex.abs_im_le_norm _).trans_eq hw1
      have hfw : ‖(f (φ₁ i)).eval w‖ ≤ (M : ℝ) * C_osc * Real.exp (K i * ρ₁) := by
        dsimp only [f]
        change ‖(Polynomial.evalRingHom w) (∑ ℓ ∈ S (φ₁ i), _)‖ ≤ _
        rw [map_sum]
        calc ‖∑ ℓ ∈ S (φ₁ i), _‖
            ≤ ∑ ℓ ∈ S (φ₁ i), ‖b' (φ₁ i) ℓ‖ * ‖(phiHermC ℓ).eval w‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
              simp
          _ ≤ ∑ _ℓ ∈ S (φ₁ i), C_osc * Real.exp (K i * ρ₁) := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              have hb1 : ‖b' (φ₁ i) ℓ‖ ≤ 1 := hb'_le1 (φ₁ i) ℓ hℓ
              have hℓle : ℓ ≤ mseq i := Finset.le_max' (S (φ₁ i)) ℓ hℓ
              have hk_le : kHerm ℓ ≤ K i := by
                dsimp only [K, kHerm]
                apply Real.sqrt_le_sqrt
                have : (ℓ : ℝ) ≤ (mseq i : ℝ) := by exact_mod_cast hℓle
                linarith
              have hexp_le : Real.exp (kHerm ℓ * |w.im|) ≤ Real.exp (K i * ρ₁) := by
                apply Real.exp_le_exp.mpr
                exact mul_le_mul hk_le hwim (abs_nonneg _) (hK_pos i).le
              calc ‖b' (φ₁ i) ℓ‖ * ‖(phiHermC ℓ).eval w‖
                  ≤ 1 * (C_osc * Real.exp (kHerm ℓ * |w.im|)) :=
                    mul_le_mul hb1 (hosc ℓ w hwnorm) (norm_nonneg _) zero_le_one
                _ ≤ C_osc * Real.exp (K i * ρ₁) := by rw [one_mul]; gcongr
          _ = ((S (φ₁ i)).card : ℝ) * (C_osc * Real.exp (K i * ρ₁)) := by simp
          _ ≤ (M : ℝ) * C_osc * Real.exp (K i * ρ₁) := by
              have hc : ((S (φ₁ i)).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hScard (φ₁ i)
              nlinarith [mul_pos hC_osc (Real.exp_pos (K i * ρ₁))]
      have hfac := congrArg (Polynomial.eval w) (hZg i).2.2.2.2.1
      rw [eval_mul] at hfac
      have hmul_eq : ‖(Z i).eval w‖ * ‖(g i).eval w‖ = ‖(f (φ₁ i)).eval w‖ := by
        rw [← norm_mul, ← hfac]
      have hZ_pos : 0 < ‖(Z i).eval w‖ := hη_pos.trans_le hZw
      calc ‖(g i).eval w‖ = ‖(f (φ₁ i)).eval w‖ / ‖(Z i).eval w‖ := by
            rw [← hmul_eq, mul_div_cancel_left₀ _ hZ_pos.ne']
        _ ≤ ((M : ℝ) * C_osc * Real.exp (K i * ρ₁)) / η :=
            div_le_div₀ (by positivity) hfw hη_pos hZw
        _ = C_tot * Real.exp (K i * ρ₁) := by dsimp only [C_tot]; ring
    -- Maximum modulus principle on ball x ρ₁ extends hg_sph to z ∈ ball x ρ ⊆ closedBall x ρ₁
    have hz_cl : z ∈ closedBall (x : ℂ) ρ₁ :=
      ball_subset_closedBall (ball_subset_ball hρρ₁.le hz)
    have hg_z : ‖(g i).eval z‖ ≤ C_tot * Real.exp (K i * ρ₁) := by
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (g i).differentiable.differentiableOn.diffContOnCl
        (fun w hw => hg_sph w (frontier_ball_subset_sphere hw))
        (subset_closure (ball_subset_ball hρρ₁.le hz))
    have hgz_pos : 0 < ‖(g i).eval z‖ := norm_pos_iff.mpr ((hZg i).2.2.2.2.2 z (ball_subset_ball hρR.le hz))
    rw [hh_re i z (ball_subset_ball hρR.le hz)]
    have hlog_le : Real.log ‖(g i).eval z‖ ≤ Real.log C_tot + K i * ρ₁ := by
      calc Real.log ‖(g i).eval z‖
          ≤ Real.log (C_tot * Real.exp (K i * ρ₁)) := Real.log_le_log hgz_pos hg_z
        _ = Real.log C_tot + K i * ρ₁ := by
            rw [Real.log_mul hC_tot.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1 : Real.log C_tot / K i ≤ |Real.log C_tot| := by
      calc Real.log C_tot / K i ≤ |Real.log C_tot| / K i :=
            div_le_div_of_nonneg_right (le_abs_self _) (hK_pos i).le
        _ ≤ |Real.log C_tot| := div_le_self (abs_nonneg _) (hK_ge1 i)
    calc Real.log ‖(g i).eval z‖ / K i
        ≤ (Real.log C_tot + K i * ρ₁) / K i := div_le_div_of_nonneg_right hlog_le (hK_pos i).le
      _ = ρ₁ + Real.log C_tot / K i := by field_simp [(hK_pos i).ne']; ring
      _ ≤ ρ₁ + |Real.log C_tot| := by linarith
  -- Step 2: Apply holomorphic_log_compactness!
  obtain ⟨φ₂, hφ₂_mono, hcomp_cases⟩ := holomorphic_log_compactness hR hh_anal hh_im hh_ub
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  -- Helper: real interval exponential decay contradiction via lem_3_1_real_lower + lem_3_2_hermite_proj!
  have hexcl_neg : ∀ (a b_end δ_nbhd α : ℝ), a < b_end → 0 < δ_nbhd → 0 < α →
      (∀ t ∈ Set.Icc a b_end, closedBall (t : ℂ) δ_nbhd ⊆ ball (x : ℂ) R) →
      ¬ (∀ᶠ (i : ℕ) in atTop, ∀ t ∈ Set.Icc a b_end, ∀ w ∈ closedBall (t : ℂ) δ_nbhd,
          (h (φ₂ i) w).re ≤ -α) := by
    intro a b_end δ_nbhd α hab hδ hα hsub hdecay
    obtain ⟨η_I, hη_I, hlow_I⟩ := lem_3_1_real_lower hab
    let Q_I : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Set.Icc a b_end
    have hQ_I : IsCompact Q_I := isCompact_Icc.image Complex.continuous_ofReal
    obtain ⟨C_proj, hC_proj, hproj⟩ := lem_3_2_hermite_proj hQ_I hδ M
    -- Since C_proj * (2 * R)^q' * (1 + K^2)^(M - 1) * exp(-α K) → 0, contradict η_I > 0!
    have hlim0 : Tendsto (fun i : ℕ =>
        C_proj * (2 * R) ^ q' * ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * Real.exp (-(α * K (φ₂ i)))))
        atTop (𝓝 0) := by
      have h1 := (tendsto_poly_mul_exp_neg hα (M - 1)).comp (hK_lim.comp hφ₂_mono.tendsto_atTop)
      simpa using h1.const_mul (C_proj * (2 * R) ^ q')
    have hev_lt : ∀ᶠ (i : ℕ) in atTop,
        C_proj * (2 * R) ^ q' * ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * Real.exp (-(α * K (φ₂ i)))) < η_I := by
      filter_upwards [hlim0.eventually (Metric.ball_mem_nhds 0 hη_I)] with i hi
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hi
      exact hi
    obtain ⟨i, hi_dec, hi_lt⟩ := (hdecay.and hev_lt).exists
    obtain ⟨t, ht, hphi_ge⟩ := hlow_I (ℓ_unit (φ i))
    have hball_bd : ∀ w ∈ closedBall (t : ℂ) δ_nbhd,
        ‖(f (φ i)).eval w‖ ≤ (2 * R) ^ q' * Real.exp (-(α * K (φ₂ i))) := by
      intro w hw
      have hwB : w ∈ ball (x : ℂ) R := hsub t ht hw
      have hfac := congrArg (Polynomial.eval w) (hZg (φ₂ i)).2.2.2.2.1
      rw [eval_mul] at hfac
      have hZ_bd : ‖(Z (φ₂ i)).eval w‖ ≤ (2 * R) ^ q' := (hZg (φ₂ i)).2.2.2.1 w hwB
      have hg_re : Real.log ‖(g (φ₂ i)).eval w‖ / K (φ₂ i) ≤ -α := by
        rw [← hh_re (φ₂ i) w hwB]; exact hi_dec t ht w hw
      have hgz_pos : 0 < ‖(g (φ₂ i)).eval w‖ := norm_pos_iff.mpr ((hZg (φ₂ i)).2.2.2.2.2 w hwB)
      have hg_bd : ‖(g (φ₂ i)).eval w‖ ≤ Real.exp (-(α * K (φ₂ i))) := by
        have hlog : Real.log ‖(g (φ₂ i)).eval w‖ ≤ -(α * K (φ₂ i)) := by
          have := (div_le_iff₀ (hK_pos (φ₂ i))).mp hg_re
          linarith
        calc ‖(g (φ₂ i)).eval w‖ = Real.exp (Real.log ‖(g (φ₂ i)).eval w‖) := (Real.exp_log hgz_pos).symm
          _ ≤ Real.exp (-(α * K (φ₂ i))) := Real.exp_le_exp.mpr hlog
      change ‖(f (φ₁ (φ₂ i))).eval w‖ ≤ _
      rw [hfac, norm_mul]
      exact mul_le_mul hZ_bd hg_bd (norm_nonneg _) (by positivity)
    have hproj_t := hproj (S (φ i)) (b' (φ i)) (mseq (φ₂ i)) (hScard (φ i))
      (fun ℓ hℓ => Finset.le_max' (S (φ i)) ℓ hℓ)
      (ℓ_unit (φ i)) (hℓ_unit_mem (φ i)) (t : ℂ) ⟨t, ht, rfl⟩
      ((2 * R) ^ q' * Real.exp (-(α * K (φ₂ i)))) (by positivity) hball_bd
    have hunit_eval : ‖(Polynomial.C (b' (φ i) (ℓ_unit (φ i))) * phiHermC (ℓ_unit (φ i))).eval (t : ℂ)‖ =
        ‖(phiHermC (ℓ_unit (φ i))).eval (t : ℂ)‖ := by
      rw [eval_mul, eval_C, norm_mul, hb'_unit (φ i), one_mul]
    rw [hunit_eval] at hproj_t
    have hm_le_K2 : (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) ≤ (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) := by
      apply pow_le_pow_left₀ (by positivity)
      have hsq : (K (φ₂ i)) ^ 2 = 2 * (mseq (φ₂ i) : ℝ) + 1 := kHerm_sq (mseq (φ₂ i))
      have hm0 : (0 : ℝ) ≤ (mseq (φ₂ i) : ℝ) := Nat.cast_nonneg _
      linarith
    have hcontra : η_I ≤ C_proj * (2 * R) ^ q' *
        ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * Real.exp (-(α * K (φ₂ i)))) := by
      calc η_I ≤ ‖(phiHermC (ℓ_unit (φ i))).eval (t : ℂ)‖ := hphi_ge
        _ ≤ C_proj * (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) * ((2 * R) ^ q' * Real.exp (-(α * K (φ₂ i)))) := hproj_t
        _ ≤ C_proj * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * ((2 * R) ^ q' * Real.exp (-(α * K (φ₂ i)))) := by gcongr
        _ = C_proj * (2 * R) ^ q' * ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * Real.exp (-(α * K (φ₂ i)))) := by ring
    linarith
  -- Exclude Case 1 (divergence to -∞) using hexcl_neg on [x - R/4, x + R/4] with δ = R/4!
  rcases hcomp_cases with hdiv | ⟨h_lim, hhlim_anal, hhlim_conv⟩
  · exfalso
    apply hexcl_neg (x - R / 4) (x + R / 4) (R / 4) 1 (by linarith) (by linarith) zero_lt_one
    · intro t ht w hw
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w - (t : ℂ)‖ ≤ R / 4 := mem_closedBall_iff_norm.mp hw
      have ht1 : ‖(t : ℂ) - (x : ℂ)‖ ≤ R / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc ‖w - (x : ℂ)‖ = ‖(w - (t : ℂ)) + ((t : ℂ) - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖w - (t : ℂ)‖ + ‖(t : ℂ) - (x : ℂ)‖ := norm_add_le _ _
        _ ≤ R / 4 + R / 4 := add_le_add hw1 ht1
        _ < R := by linarith
    · have hQ_sub : closedBall (x : ℂ) (R / 2) ⊆ ball (x : ℂ) R := closedBall_subset_ball (by linarith)
      filter_upwards [hdiv (closedBall (x : ℂ) (R / 2)) (isCompact_closedBall _ _) hQ_sub 1] with i hi t ht w hw
      apply hi w
      rw [mem_closedBall, dist_eq_norm]
      have hw1 : ‖w - (t : ℂ)‖ ≤ R / 4 := mem_closedBall_iff_norm.mp hw
      have ht1 : ‖(t : ℂ) - (x : ℂ)‖ ≤ R / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc ‖w - (x : ℂ)‖ = ‖(w - (t : ℂ)) + ((t : ℂ) - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖w - (t : ℂ)‖ + ‖(t : ℂ) - (x : ℂ)‖ := norm_add_le _ _
        _ ≤ R / 4 + R / 4 := add_le_add hw1 ht1
        _ = R / 2 := by ring
  -- Now h (φ₂ i) → h_lim uniformly on compact subsets of ball x R!
  -- Useful consequence: for any z ∈ ball x R \ E, Real.log ‖f (φ i) z‖ / K (φ₂ i) → (h_lim z).re
  have hlogf_lim : ∀ z ∈ ball (x : ℂ) R, z ∉ E →
      Tendsto (fun i => Real.log ‖(f (φ i)).eval z‖ / K (φ₂ i)) atTop (𝓝 (h_lim z).re) := by
    intro z hz hzE
    have hZlim_ne : Z_lim.eval z ≠ 0 := fun h0 => hzE ((hE_iff z).mpr h0)
    have hZ_lim_z : Tendsto (fun i => (Z (φ₂ i)).eval z) atTop (𝓝 (Z_lim.eval z)) := by
      have hu := (hZ_unif {z} isCompact_singleton).1
      have h1 := hu.tendsto_at (Set.mem_singleton z)
      exact h1.comp hφ₂_mono.tendsto_atTop
    have hlogZ_div : Tendsto (fun i => Real.log ‖(Z (φ₂ i)).eval z‖ / K (φ₂ i)) atTop (𝓝 0) := by
      have hlogZ : Tendsto (fun i => Real.log ‖(Z (φ₂ i)).eval z‖) atTop (𝓝 (Real.log ‖Z_lim.eval z‖)) :=
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hZlim_ne)).tendsto.comp hZ_lim_z.norm
      exact hlogZ.div_atTop (hK_lim.comp hφ₂_mono.tendsto_atTop)
    have hh_z : Tendsto (fun i => (h (φ₂ i) z).re) atTop (𝓝 (h_lim z).re) := by
      have hu := (hhlim_conv {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)).1
      exact Complex.continuous_re.continuousAt.tendsto.comp (hu.tendsto_at (Set.mem_singleton z))
    have hsum := hlogZ_div.add hh_z
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    have hZ_ev_ne : ∀ᶠ (i : ℕ) in atTop, (Z (φ₂ i)).eval z ≠ 0 :=
      hZ_lim_z.eventually (isOpen_ne.mem_nhds hZlim_ne)
    filter_upwards [hZ_ev_ne] with i hZi
    have hfac := congrArg (Polynomial.eval z) (hZg (φ₂ i)).2.2.2.2.1
    rw [eval_mul] at hfac
    have hgi : (g (φ₂ i)).eval z ≠ 0 := (hZg (φ₂ i)).2.2.2.2.2 z hz
    rw [hh_re (φ₂ i) z hz, ← add_div, ← Real.log_mul (norm_ne_zero_iff.mpr hZi) (norm_ne_zero_iff.mpr hgi),
      ← norm_mul, ← hfac]
    rfl
  -- Step 2a: Re (h_lim t) = 0 for all t ∈ (x - R, x + R)
  have hhlim_real_zero : ∀ t : ℝ, |t - x| < R → (h_lim (t : ℂ)).re = 0 := by
    -- First show Re (h_lim t) ≤ 0 on (x - R, x + R)
    have hle0 : ∀ t : ℝ, |t - x| < R → (h_lim (t : ℂ)).re ≤ 0 := by
      intro t ht
      have hle0_off : ∀ s : ℝ, |s - x| < R → (s : ℂ) ∉ E → (h_lim (s : ℂ)).re ≤ 0 := by
        intro s hs hsE
        have hsB : (s : ℂ) ∈ ball (x : ℂ) R := by
          rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hs
        let ρ_s : ℝ := |s| + 1
        obtain ⟨C_s, hC_s, hosc_s⟩ := lem_3_1_upper (show 0 < ρ_s by dsimp only [ρ_s]; positivity)
        have hbd : ∀ i, ‖(f (φ i)).eval (s : ℂ)‖ ≤ (M : ℝ) * C_s := by
          intro i
          dsimp only [f]
          change ‖(Polynomial.evalRingHom (s : ℂ)) (∑ ℓ ∈ S (φ i), _)‖ ≤ _
          rw [map_sum]
          calc ‖∑ ℓ ∈ S (φ i), _‖
              ≤ ∑ ℓ ∈ S (φ i), ‖b' (φ i) ℓ‖ * ‖(phiHermC ℓ).eval (s : ℂ)‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
                simp
            _ ≤ ∑ _ℓ ∈ S (φ i), C_s := by
                refine Finset.sum_le_sum fun ℓ hℓ => ?_
                have h1 := hb'_le1 (φ i) ℓ hℓ
                have h2 := hosc_s ℓ (s : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; dsimp only [ρ_s]; linarith)
                simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h2
                calc ‖b' (φ i) ℓ‖ * ‖(phiHermC ℓ).eval (s : ℂ)‖ ≤ 1 * C_s :=
                      mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
                  _ = C_s := one_mul C_s
            _ = ((S (φ i)).card : ℝ) * C_s := by simp
            _ ≤ (M : ℝ) * C_s := by
                have hc : ((S (φ i)).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hScard (φ i)
                nlinarith
        have hlog_bd : ∀ i, Real.log ‖(f (φ i)).eval (s : ℂ)‖ / K (φ₂ i) ≤
            max (Real.log ((M : ℝ) * C_s)) 0 / K (φ₂ i) := by
          intro i
          apply div_le_div_of_nonneg_right _ (hK_pos (φ₂ i)).le
          by_cases hf0 : (f (φ i)).eval (s : ℂ) = 0
          · rw [hf0, norm_zero, Real.log_zero]; exact le_max_right _ _
          · exact (Real.log_le_log (norm_pos_iff.mpr hf0) (hbd i)).trans (le_max_left _ _)
        have hlim_rhs : Tendsto (fun i => max (Real.log ((M : ℝ) * C_s)) 0 / K (φ₂ i)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (hK_lim.comp hφ₂_mono.tendsto_atTop)
        exact le_of_tendsto_of_tendsto (hlogf_lim (s : ℂ) hsB hsE) hlim_rhs (Eventually.of_forall hlog_bd)
      -- Extend across the finite set E by continuity of s ↦ (h_lim s).re!
      by_contra hpos
      push Not at hpos
      have htB : (t : ℂ) ∈ ball (x : ℂ) R := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact ht
      have hcont_t : ContinuousAt (fun s : ℝ => (h_lim (s : ℂ)).re) t :=
        (Complex.continuous_re.continuousAt.comp ((hhlim_anal (t : ℂ) htB).continuousAt)).comp
          Complex.continuous_ofReal.continuousAt
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_t ((h_lim (t : ℂ)).re / 2) (half_pos hpos)
      let δ' : ℝ := min δ ((R - |t - x|) / 2)
      have hδ'pos : 0 < δ' := lt_min hδpos (half_pos (sub_pos.mpr ht))
      have hIinf : (Set.Ioo t (t + δ')).Infinite := Set.Ioo_infinite (by linarith)
      have hEreal : ({s : ℝ | (s : ℂ) ∈ E}).Finite :=
        (Finset.finite_toSet E).preimage (Complex.ofReal_injective.injOn)
      obtain ⟨s, hsI, hsE⟩ := (hIinf.sdiff hEreal).nonempty
      have hs_dist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsI.1)]
        exact (sub_lt_iff_lt_add'.mpr hsI.2).trans_le (min_le_left _ _)
      have hs_ltR : |s - x| < R := by
        have h1 : |s - t| < (R - |t - x|) / 2 := by
          rw [abs_of_pos (sub_pos.mpr hsI.1)]
          exact (sub_lt_iff_lt_add'.mpr hsI.2).trans_le (min_le_right _ _)
        calc |s - x| = |(s - t) + (t - x)| := by ring_nf
          _ ≤ |s - t| + |t - x| := abs_add_le _ _
          _ < R := by linarith
      have hgt0 : 0 < (h_lim (s : ℂ)).re := by
        have := hδ hs_dist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      linarith [hle0_off s hs_ltR hsE]
    -- Now exclude (h_lim t).re < 0 via hexcl_neg!
    intro t ht
    apply le_antisymm (hle0 t ht)
    by_contra hneg
    push Not at hneg
    let α : ℝ := -(h_lim (t : ℂ)).re / 4
    have hα : 0 < α := by dsimp only [α]; linarith
    have htB : (t : ℂ) ∈ ball (x : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    have hcont : ContinuousAt (fun w : ℂ => (h_lim w).re) (t : ℂ) :=
      Complex.continuous_re.continuousAt.comp (hhlim_anal (t : ℂ) htB).continuousAt
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont α hα
    let δ : ℝ := min (δ₀ / 4) ((R - |t - x|) / 4)
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hcl_sub : closedBall (t : ℂ) (2 * δ) ⊆ ball (x : ℂ) R := fun w hw => by
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w - (t : ℂ)‖ ≤ 2 * δ := mem_closedBall_iff_norm.mp hw
      have ht1 : ‖(t : ℂ) - (x : ℂ)‖ = |t - x| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h2δ : 2 * δ ≤ (R - |t - x|) / 2 := by
        have := min_le_right (δ₀ / 4) ((R - |t - x|) / 4); linarith
      calc ‖w - (x : ℂ)‖ = ‖(w - (t : ℂ)) + ((t : ℂ) - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖w - (t : ℂ)‖ + ‖(t : ℂ) - (x : ℂ)‖ := norm_add_le _ _
        _ < R := by linarith
    have hhlim_le : ∀ w ∈ closedBall (t : ℂ) (2 * δ), (h_lim w).re ≤ -3 * α := by
      intro w hw
      have hw_dist : dist w (t : ℂ) < δ₀ := by
        calc dist w (t : ℂ) ≤ 2 * δ := mem_closedBall.mp hw
          _ ≤ δ₀ / 2 := by have := min_le_left (δ₀ / 4) ((R - |t - x|) / 4); linarith
          _ < δ₀ := half_lt_self hδ₀pos
      have h := hδ₀ hw_dist
      rw [Real.dist_eq, abs_lt] at h
      dsimp only [α] at h ⊢; linarith
    have hunif_cl := (hhlim_conv (closedBall (t : ℂ) (2 * δ)) (isCompact_closedBall _ _) hcl_sub).1
    apply hexcl_neg (t - δ) (t + δ) δ α (by linarith) hδpos hα
    · intro s hs w hw
      apply hcl_sub
      rw [mem_closedBall, dist_eq_norm]
      have hw1 : ‖w - (s : ℂ)‖ ≤ δ := mem_closedBall_iff_norm.mp hw
      have hs1 : ‖(s : ℂ) - (t : ℂ)‖ ≤ δ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc ‖w - (t : ℂ)‖ = ‖(w - (s : ℂ)) + ((s : ℂ) - (t : ℂ))‖ := by ring_nf
        _ ≤ ‖w - (s : ℂ)‖ + ‖(s : ℂ) - (t : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * δ := by linarith
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cl α hα] with i hi s hs w hw
      have hw2 : w ∈ closedBall (t : ℂ) (2 * δ) := by
        rw [mem_closedBall, dist_eq_norm]
        have hw1 : ‖w - (s : ℂ)‖ ≤ δ := mem_closedBall_iff_norm.mp hw
        have hs1 : ‖(s : ℂ) - (t : ℂ)‖ ≤ δ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        calc ‖w - (t : ℂ)‖ = ‖(w - (s : ℂ)) + ((s : ℂ) - (t : ℂ))‖ := by ring_nf
          _ ≤ ‖w - (s : ℂ)‖ + ‖(s : ℂ) - (t : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 * δ := by linarith
      have hre_diff : |(h_lim w).re - (h (φ₂ i) w).re| < α := by
        have h1 : ‖h_lim w - h (φ₂ i) w‖ < α := by simpa [dist_eq_norm] using hi w hw2
        exact (Complex.abs_re_le_norm _).trans_lt h1
      linarith [(abs_lt.mp hre_diff).1, hhlim_le w hw2]
  -- Step 2b: Conjugation symmetry (h_lim (conj z)).re = (h_lim z).re on ball x R
  have hhlim_symm : ∀ z ∈ ball (x : ℂ) R, (h_lim (conj z)).re = (h_lim z).re := by
    let E_sym : Finset ℂ := E ∪ E.image conj
    have hconj_ball : ∀ z ∈ ball (x : ℂ) R, conj z ∈ ball (x : ℂ) R := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have heq : conj z - (x : ℂ) = conj (z - (x : ℂ)) := by simp
      rwa [heq, Complex.norm_conj]
    -- Inequality (h_lim (conj z)).re ≤ (h_lim z).re off E_sym
    have hle_off : ∀ z ∈ ball (x : ℂ) R, z ∉ E_sym → (h_lim (conj z)).re ≤ (h_lim z).re := by
      intro z hz hzE
      have hznotE : z ∉ E := fun h => hzE (Finset.mem_union_left _ h)
      have hconjnotE : conj z ∉ E := fun h => hzE (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨conj z, h, Complex.conj_conj z⟩))
      have hcont_z : ContinuousAt (fun w : ℂ => (h_lim w).re) z :=
        Complex.continuous_re.continuousAt.comp (hhlim_anal z hz).continuousAt
      -- Show (h_lim (conj z)).re ≤ (h_lim z).re + η for every η > 0!
      apply le_of_forall_pos_le_add
      intro η hη
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_z (η / 4) (by linarith)
      have hdist_R : 0 < R - ‖z - (x : ℂ)‖ := sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hz)
      let ε : ℝ := min (δ₁ / 2) ((R - ‖z - (x : ℂ)‖) / 2)
      have hεpos : 0 < ε := lt_min (half_pos hδ₁pos) (half_pos hdist_R)
      have hcl_sub : closedBall z ε ⊆ ball (x : ℂ) R := fun w hw => by
        rw [mem_ball, dist_eq_norm]
        have hw1 : ‖w - z‖ ≤ ε := mem_closedBall_iff_norm.mp hw
        have hεR : ε ≤ (R - ‖z - (x : ℂ)‖) / 2 := min_le_right _ _
        calc ‖w - (x : ℂ)‖ = ‖(w - z) + (z - (x : ℂ))‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - (x : ℂ)‖ := norm_add_le _ _
          _ < R := by linarith
      obtain ⟨C_p, hC_p, hproj⟩ := lem_3_2_hermite_proj (isCompact_singleton (x := z)) hεpos M
      -- On closedBall z ε, (h (φ₂ i) w).re ≤ (h_lim z).re + η / 2 for large i
      have hunif_cl := (hhlim_conv (closedBall z ε) (isCompact_closedBall z ε) hcl_sub).1
      have hf_cl_bd : ∀ᶠ (i : ℕ) in atTop, ∀ w ∈ closedBall z ε,
          ‖(f (φ i)).eval w‖ ≤ (2 * R) ^ q' * Real.exp (((h_lim z).re + η / 2) * K (φ₂ i)) := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cl (η / 4) (by linarith)] with i hi w hw
        have hwB : w ∈ ball (x : ℂ) R := hcl_sub hw
        have hre1 : (h_lim w).re ≤ (h_lim z).re + η / 4 := by
          have hw_dist : dist w z < δ₁ := (mem_closedBall.mp hw).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hδ₁pos))
          have h := hδ₁ hw_dist
          rw [Real.dist_eq, abs_lt] at h; linarith
        have hre2 : (h (φ₂ i) w).re ≤ (h_lim w).re + η / 4 := by
          have h1 : ‖h_lim w - h (φ₂ i) w‖ < η / 4 := by simpa [dist_eq_norm] using hi w hw
          have h2 := (Complex.abs_re_le_norm _).trans_lt h1
          rw [Complex.sub_re, abs_lt] at h2
          linarith
        have hg_re : Real.log ‖(g (φ₂ i)).eval w‖ / K (φ₂ i) ≤ (h_lim z).re + η / 2 := by
          rw [← hh_re (φ₂ i) w hwB]; linarith
        have hgz_pos : 0 < ‖(g (φ₂ i)).eval w‖ := norm_pos_iff.mpr ((hZg (φ₂ i)).2.2.2.2.2 w hwB)
        have hg_bd : ‖(g (φ₂ i)).eval w‖ ≤ Real.exp (((h_lim z).re + η / 2) * K (φ₂ i)) := by
          have hlog : Real.log ‖(g (φ₂ i)).eval w‖ ≤ ((h_lim z).re + η / 2) * K (φ₂ i) :=
            (div_le_iff₀ (hK_pos (φ₂ i))).mp hg_re
          calc ‖(g (φ₂ i)).eval w‖ = Real.exp (Real.log ‖(g (φ₂ i)).eval w‖) := (Real.exp_log hgz_pos).symm
            _ ≤ Real.exp (((h_lim z).re + η / 2) * K (φ₂ i)) := Real.exp_le_exp.mpr hlog
        have hfac := congrArg (Polynomial.eval w) (hZg (φ₂ i)).2.2.2.2.1
        rw [eval_mul] at hfac
        change ‖(f (φ₁ (φ₂ i))).eval w‖ ≤ _
        rw [hfac, norm_mul]
        exact mul_le_mul ((hZg (φ₂ i)).2.2.2.1 w hwB) hg_bd (norm_nonneg _) (by positivity)
      -- Sum lem_3_2_hermite_proj + reflection equality at conj z
      have hf_conj_ne : ∀ᶠ (i : ℕ) in atTop, (f (φ i)).eval (conj z) ≠ 0 := by
        have hZlim_conj : Z_lim.eval (conj z) ≠ 0 := fun h0 => hconjnotE ((hE_iff (conj z)).mpr h0)
        have hZ_lim_conj : Tendsto (fun i => (Z (φ₂ i)).eval (conj z)) atTop (𝓝 (Z_lim.eval (conj z))) :=
          ((hZ_unif {conj z} isCompact_singleton).1.tendsto_at (Set.mem_singleton (conj z))).comp
            hφ₂_mono.tendsto_atTop
        filter_upwards [hZ_lim_conj.eventually (isOpen_ne.mem_nhds hZlim_conj)] with i hZi
        have hfac := congrArg (Polynomial.eval (conj z)) (hZg (φ₂ i)).2.2.2.2.1
        rw [eval_mul] at hfac
        change (f (φ₁ (φ₂ i))).eval (conj z) ≠ 0
        rw [hfac]
        exact mul_ne_zero hZi ((hZg (φ₂ i)).2.2.2.2.2 (conj z) (hconj_ball z hz))
      have hrefl_bd : ∀ᶠ (i : ℕ) in atTop,
          Real.log ‖(f (φ i)).eval (conj z)‖ / K (φ₂ i) ≤
            (h_lim z).re + η / 2 +
            Real.log ((M : ℝ) * C_p * (2 * R) ^ q') / K (φ₂ i) +
            Real.log ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1)) / K (φ₂ i) := by
        filter_upwards [hf_cl_bd, hf_conj_ne] with i hbd_i hf0
        let B_f : ℝ := (2 * R) ^ q' * Real.exp (((h_lim z).re + η / 2) * K (φ₂ i))
        have htot : ‖(f (φ i)).eval (conj z)‖ ≤
            ((M : ℝ) * C_p * (2 * R) ^ q') * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) *
              Real.exp (((h_lim z).re + η / 2) * K (φ₂ i)) := by
          dsimp only [f]
          change ‖(Polynomial.evalRingHom (conj z)) (∑ ℓ ∈ S (φ i), _)‖ ≤ _
          rw [map_sum]
          calc ‖∑ ℓ ∈ S (φ i), _‖
              ≤ ∑ ℓ ∈ S (φ i), ‖(Polynomial.C (b' (φ i) ℓ) * phiHermC ℓ).eval (conj z)‖ := norm_sum_le _ _
            _ = ∑ ℓ ∈ S (φ i), ‖(Polynomial.C (b' (φ i) ℓ) * phiHermC ℓ).eval z‖ := by
                refine Finset.sum_congr rfl fun ℓ _ => norm_C_mul_eval_map_conj _ _ _
            _ ≤ ∑ _ℓ ∈ S (φ i), C_p * (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) * B_f := by
                refine Finset.sum_le_sum fun ℓ hℓ => hproj (S (φ i)) (b' (φ i)) (mseq (φ₂ i))
                  (hScard (φ i)) (fun q hq => Finset.le_max' (S (φ i)) q hq)
                  ℓ hℓ z (Set.mem_singleton z) B_f (by positivity) hbd_i
            _ ≤ (M : ℝ) * (C_p * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * B_f) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                have hc : ((S (φ i)).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hScard (φ i)
                have hm : (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) ≤ (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) := by
                  apply pow_le_pow_left₀ (by positivity)
                  have hsq : (K (φ₂ i)) ^ 2 = 2 * (mseq (φ₂ i) : ℝ) + 1 := kHerm_sq (mseq (φ₂ i))
                  linarith [Nat.cast_nonneg (α := ℝ) (mseq (φ₂ i))]
                have h1 : C_p * (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) * B_f ≤
                    C_p * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * B_f := by gcongr
                exact mul_le_mul hc h1 (by positivity) (Nat.cast_nonneg M)
            _ = ((M : ℝ) * C_p * (2 * R) ^ q') * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) *
                  Real.exp (((h_lim z).re + η / 2) * K (φ₂ i)) := by dsimp only [B_f]; ring
        have hC_pos : 0 < (M : ℝ) * C_p * (2 * R) ^ q' := by
          have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hpoly_pos : 0 < (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) := by positivity
        have hlog := Real.log_le_log (norm_pos_iff.mpr hf0) htot
        rw [Real.log_mul (mul_pos hC_pos hpoly_pos).ne' (Real.exp_pos _).ne',
          Real.log_mul hC_pos.ne' hpoly_pos.ne', Real.log_exp] at hlog
        have hk := hK_pos (φ₂ i)
        have hdiv := div_le_div_of_nonneg_right hlog hk.le
        calc Real.log ‖(f (φ i)).eval (conj z)‖ / K (φ₂ i)
            ≤ (Real.log ((M : ℝ) * C_p * (2 * R) ^ q') +
                Real.log ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1)) +
                ((h_lim z).re + η / 2) * K (φ₂ i)) / K (φ₂ i) := hdiv
          _ = (h_lim z).re + η / 2 +
              Real.log ((M : ℝ) * C_p * (2 * R) ^ q') / K (φ₂ i) +
              Real.log ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1)) / K (φ₂ i) := by
            field_simp [hk.ne']; ring
      have hrhs_lim : Tendsto (fun i =>
          (h_lim z).re + η / 2 +
          Real.log ((M : ℝ) * C_p * (2 * R) ^ q') / K (φ₂ i) +
          Real.log ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1)) / K (φ₂ i))
          atTop (𝓝 ((h_lim z).re + η / 2)) := by
        have h1 : Tendsto (fun i => Real.log ((M : ℝ) * C_p * (2 * R) ^ q') / K (φ₂ i)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (hK_lim.comp hφ₂_mono.tendsto_atTop)
        have h2 : Tendsto (fun i => Real.log ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1)) / K (φ₂ i)) atTop (𝓝 0) :=
          (tendsto_log_poly_div (M - 1)).comp (hK_lim.comp hφ₂_mono.tendsto_atTop)
        simpa using ((tendsto_const_nhds.add h1).add h2)
      have hle_half := le_of_tendsto_of_tendsto (hlogf_lim (conj z) (hconj_ball z hz) hconjnotE)
        hrhs_lim hrefl_bd
      linarith
    -- Extend equality across finite set E_sym by continuity!
    intro z hz
    have hcont_diff : ContinuousAt (fun w : ℂ => (h_lim (conj w)).re - (h_lim w).re) z :=
      (Complex.continuous_re.continuousAt.comp
        ((hhlim_anal (conj z) (hconj_ball z hz)).continuousAt.comp Complex.continuous_conj.continuousAt)).sub
        (Complex.continuous_re.continuousAt.comp (hhlim_anal z hz).continuousAt)
    have hzero_off : ∀ w ∈ ball (x : ℂ) R, w ∉ E_sym → (h_lim (conj w)).re - (h_lim w).re = 0 := by
      intro w hw hwE
      have h1 := hle_off w hw hwE
      have hconj_notE : conj w ∉ E_sym := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hE | hEim
        · exact hwE (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conj w, hE, Complex.conj_conj w⟩))
        · obtain ⟨u, huE, huEq⟩ := Finset.mem_image.mp hEim
          have hw_eq : w = u := by
            have := congrArg conj huEq
            simpa using this.symm
          exact hwE (Finset.mem_union_left _ (hw_eq ▸ huE))
      have h2 := hle_off (conj w) (hconj_ball w hw) hconj_notE
      rw [Complex.conj_conj] at h2
      linarith
    -- If (h_lim (conj z)).re - (h_lim z).re ≠ 0, open neighborhood avoids E_sym at some point!
    by_contra hne
    have hne0 : (h_lim (conj z)).re - (h_lim z).re ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_diff
      (|(h_lim (conj z)).re - (h_lim z).re| / 2) (half_pos (abs_pos.mpr hne0))
    let δ' : ℝ := min δ (R - ‖z - (x : ℂ)‖)
    have hδ'pos : 0 < δ' := lt_min hδpos (sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hz))
    have hball_inf : (ball z δ').Infinite := by
      have hinj : Set.InjOn (fun t : ℝ => z + (t : ℂ)) (Set.Ioo 0 δ') := fun a _ b _ h =>
        Complex.ofReal_injective (add_left_cancel h)
      refine ((Set.Ioo_infinite hδ'pos).image hinj).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    obtain ⟨w, hw_ball, hw_notE⟩ := (hball_inf.sdiff (Finset.finite_toSet E_sym)).nonempty
    have hw_inR : w ∈ ball (x : ℂ) R := by
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w - z‖ < δ' := by simpa [mem_ball, dist_eq_norm] using hw_ball
      have hδ'R : δ' ≤ R - ‖z - (x : ℂ)‖ := min_le_right _ _
      calc ‖w - (x : ℂ)‖ = ‖(w - z) + (z - (x : ℂ))‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - (x : ℂ)‖ := norm_add_le _ _
        _ < R := by linarith
    have hw_dist : dist w z < δ := (mem_ball.mp hw_ball).trans_le (min_le_left _ _)
    have hdiff_lt := hδ hw_dist
    rw [hzero_off w hw_inR hw_notE, Real.dist_eq, zero_sub, abs_neg] at hdiff_lt
    linarith [abs_pos.mpr hne0]
  -- Step 2c: Therefore Re (h_lim z) = 0 on ALL of ball x R!
  have hhlim_zero : ∀ z ∈ ball (x : ℂ) R, (h_lim z).re = 0 :=
    re_eq_zero_of_re_conj_symm_of_real_zero hR hhlim_anal hhlim_symm hhlim_real_zero
  -- Step 3: Exponential decay of top coefficient and Rouché on sphere x ρ!
  obtain ⟨ρ, hR'ρ, hρR, hρ_avoid⟩ := exists_circle_disjoint_finset (x : ℂ) hRR' E
  have hρ_pos : 0 < ρ := hR'.trans hR'ρ
  let r₁ : ℝ := (ρ + R) / 2
  have hρr₁ : ρ < r₁ := by dsimp only [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := hρ_pos.trans hρr₁
  let δ_gap : ℝ := (r₁ - ρ) / 6
  have hδ_gap : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  -- Lower bound on ‖f (φ i) z‖ on sphere x ρ: ≥ exp(-δ_gap * K (φ₂ i))
  have hZlim_ne_sph : ∀ z ∈ sphere (x : ℂ) ρ, Z_lim.eval z ≠ 0 := fun z hz h0 =>
    hρ_avoid z ((hE_iff z).mpr h0) (mem_sphere_iff_norm.mp hz)
  obtain ⟨z_min, hz_min, hZmin⟩ := (isCompact_sphere (x : ℂ) ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ_pos.le) (Polynomial.continuous Z_lim).norm.continuousOn
  let η_Z : ℝ := ‖Z_lim.eval z_min‖ / 2
  have hη_Z : 0 < η_Z := half_pos (norm_pos_iff.mpr (hZlim_ne_sph z_min hz_min))
  have hf_sph_low : ∀ᶠ (i : ℕ) in atTop, ∀ z ∈ sphere (x : ℂ) ρ,
      Real.exp (-(δ_gap * K (φ₂ i))) ≤ ‖(f (φ i)).eval z‖ := by
    have hZ_ev := hφ₂_mono.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (hZ_unif (sphere (x : ℂ) ρ) (isCompact_sphere _ _)).1
        η_Z hη_Z)
    have hh_ev := Metric.tendstoUniformlyOn_iff.mp
      (hhlim_conv (sphere (x : ℂ) ρ) (isCompact_sphere _ _) (sphere_subset_ball hρR)).1
      (δ_gap / 2) (half_pos hδ_gap)
    have hK_ev : ∀ᶠ (i : ℕ) in atTop, |Real.log η_Z| / (δ_gap / 2) ≤ K (φ₂ i) :=
      (Filter.tendsto_atTop.mp (hK_lim.comp hφ₂_mono.tendsto_atTop)) (|Real.log η_Z| / (δ_gap / 2))
    filter_upwards [hZ_ev, hh_ev, hK_ev] with i hZi hhi hKi z hz
    have hZw : η_Z ≤ ‖(Z (φ₂ i)).eval z‖ := by
      have h1 : ‖Z_lim.eval z - (Z (φ₂ i)).eval z‖ < η_Z := by simpa [dist_eq_norm] using hZi z hz
      have h2 : 2 * η_Z ≤ ‖Z_lim.eval z‖ := by
        have hminz : ‖Z_lim.eval z_min‖ ≤ ‖Z_lim.eval z‖ := hZmin hz
        dsimp only [η_Z]; linarith
      linarith [norm_sub_norm_le (Z_lim.eval z) ((Z (φ₂ i)).eval z)]
    have hzB : z ∈ ball (x : ℂ) R := sphere_subset_ball hρR hz
    have hre_ge : -(δ_gap / 2) ≤ (h (φ₂ i) z).re := by
      have h1 : ‖h_lim z - h (φ₂ i) z‖ < δ_gap / 2 := by simpa [dist_eq_norm] using hhi z hz
      have h2 := (Complex.abs_re_le_norm _).trans_lt h1
      rw [Complex.sub_re, hhlim_zero z hzB, zero_sub, abs_neg] at h2
      linarith [(abs_lt.mp h2).1]
    have hg_ge : Real.exp (-(δ_gap / 2 * K (φ₂ i))) ≤ ‖(g (φ₂ i)).eval z‖ := by
      rw [hh_re (φ₂ i) z hzB] at hre_ge
      have hlog : -(δ_gap / 2 * K (φ₂ i)) ≤ Real.log ‖(g (φ₂ i)).eval z‖ := by
        have := (le_div_iff₀ (hK_pos (φ₂ i))).mp hre_ge; linarith
      have hgz_pos : 0 < ‖(g (φ₂ i)).eval z‖ := norm_pos_iff.mpr ((hZg (φ₂ i)).2.2.2.2.2 z hzB)
      calc Real.exp (-(δ_gap / 2 * K (φ₂ i))) ≤ Real.exp (Real.log ‖(g (φ₂ i)).eval z‖) :=
            Real.exp_le_exp.mpr hlog
        _ = ‖(g (φ₂ i)).eval z‖ := Real.exp_log hgz_pos
    have hη_ge : Real.exp (-(δ_gap / 2 * K (φ₂ i))) ≤ η_Z := by
      have h1 : |Real.log η_Z| ≤ δ_gap / 2 * K (φ₂ i) := by
        have := (div_le_iff₀ (half_pos hδ_gap)).mp hKi; linarith
      have h2 : -(δ_gap / 2 * K (φ₂ i)) ≤ Real.log η_Z := by linarith [neg_abs_le (Real.log η_Z)]
      calc Real.exp (-(δ_gap / 2 * K (φ₂ i))) ≤ Real.exp (Real.log η_Z) := Real.exp_le_exp.mpr h2
        _ = η_Z := Real.exp_log hη_Z
    have hfac := congrArg (Polynomial.eval z) (hZg (φ₂ i)).2.2.2.2.1
    rw [eval_mul] at hfac
    change Real.exp (-(δ_gap * K (φ₂ i))) ≤ ‖(f (φ₁ (φ₂ i))).eval z‖
    rw [hfac, norm_mul]
    calc Real.exp (-(δ_gap * K (φ₂ i)))
        = Real.exp (-(δ_gap / 2 * K (φ₂ i))) * Real.exp (-(δ_gap / 2 * K (φ₂ i))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ ‖(Z (φ₂ i)).eval z‖ * ‖(g (φ₂ i)).eval z‖ :=
          mul_le_mul (hη_ge.trans hZw) hg_ge (Real.exp_pos _).le (hη_Z.le.trans hZw)
  -- Upper bound on ‖f (φ i) w‖ on closedBall z₁ ε₁ (z₁ = x + i * r₁)
  let z₁ : ℂ := (x : ℂ) + (r₁ : ℂ) * Complex.I
  let ε₁ : ℝ := (R - r₁) / 2
  have hε₁ : 0 < ε₁ := half_pos (sub_pos.mpr hr₁R)
  have hcl₁_sub : closedBall z₁ ε₁ ⊆ ball (x : ℂ) R := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    have hw1 : ‖w - z₁‖ ≤ ε₁ := mem_closedBall_iff_norm.mp hw
    have hz1 : ‖z₁ - (x : ℂ)‖ = r₁ := by
      simp [z₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    calc ‖w - (x : ℂ)‖ = ‖(w - z₁) + (z₁ - (x : ℂ))‖ := by ring_nf
      _ ≤ ‖w - z₁‖ + ‖z₁ - (x : ℂ)‖ := norm_add_le _ _
      _ < R := by linarith [show ε₁ = (R - r₁) / 2 from rfl]
  obtain ⟨C_p1, hC_p1, hproj1⟩ := lem_3_2_hermite_proj (isCompact_singleton (x := z₁)) hε₁ M
  let ρ_abs : ℝ := |x| + R + 1
  obtain ⟨C_osc, hC_osc, hosc⟩ := lem_3_1_upper (show 0 < ρ_abs by dsimp only [ρ_abs]; positivity)
  -- Growth of φ_{mseq (φ₂ i)} at z₁ (Im z₁ = r₁ > 0)
  have hz₁_im : z₁.im = r₁ := by simp [z₁]
  have hgrow := (lem_3_1_upper_half_growth (z := z₁) (by rw [hz₁_im]; exact hr₁_pos)).comp
    (hmseq_lim.comp hφ₂_mono.tendsto_atTop)
  rw [hz₁_im] at hgrow
  -- Combine to show ‖b'_top * φ_top(z)‖ < ‖f(z)‖ on sphere x ρ for large i!
  have hrouche_ev : ∀ᶠ (i : ℕ) in atTop,
      ∀ z ∈ sphere (x : ℂ) ρ,
        ‖(Polynomial.C (b' (φ i) (mseq (φ₂ i))) * phiHermC (mseq (φ₂ i))).eval z‖ <
          ‖(f (φ i)).eval z‖ := by
    have hh_cl₁ := Metric.tendstoUniformlyOn_iff.mp
      (hhlim_conv (closedBall z₁ ε₁) (isCompact_closedBall _ _) hcl₁_sub).1 δ_gap hδ_gap
    have hgrow_ev : ∀ᶠ (i : ℕ) in atTop,
        r₁ - δ_gap < Real.log ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ / K (φ₂ i) := by
      filter_upwards [hgrow.eventually (Metric.ball_mem_nhds r₁ hδ_gap)] with i hi
      rw [Real.dist_eq, abs_lt] at hi
      dsimp only [Function.comp_apply] at hi
      change r₁ - δ_gap < Real.log ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ / kHerm (mseq (φ₂ i))
      linarith
    have hdecay_pref : ∀ᶠ (i : ℕ) in atTop,
        C_osc * C_p1 * (2 * R) ^ q' *
          ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * Real.exp (-(δ_gap * K (φ₂ i)))) < 1 := by
      have hlim := ((tendsto_poly_mul_exp_neg hδ_gap (M - 1)).comp
        (hK_lim.comp hφ₂_mono.tendsto_atTop)).const_mul (C_osc * C_p1 * (2 * R) ^ q')
      rw [mul_zero] at hlim
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with i hi
      dsimp only [Function.comp_apply] at hi
      have hnonneg : 0 ≤ C_osc * C_p1 * (2 * R) ^ q' *
          ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * Real.exp (-(δ_gap * K (φ₂ i)))) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC_osc.le hC_p1.le) (pow_nonneg (by linarith) _))
          (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hi
      exact hi
    filter_upwards [hf_sph_low, hh_cl₁, hgrow_ev, hdecay_pref] with i hlow_i hcl_i hgr_i hpref_i z hz
    -- Bound ‖f (φ i) w‖ on closedBall z₁ ε₁
    have hf_cl₁_bd : ∀ w ∈ closedBall z₁ ε₁,
        ‖(f (φ i)).eval w‖ ≤ (2 * R) ^ q' * Real.exp (δ_gap * K (φ₂ i)) := by
      intro w hw
      have hwB : w ∈ ball (x : ℂ) R := hcl₁_sub hw
      have hre_le : (h (φ₂ i) w).re ≤ δ_gap := by
        have h1 : ‖h_lim w - h (φ₂ i) w‖ < δ_gap := by simpa [dist_eq_norm] using hcl_i w hw
        have h2 := (Complex.abs_re_le_norm _).trans_lt h1
        rw [Complex.sub_re, hhlim_zero w hwB, zero_sub, abs_neg] at h2
        linarith [(abs_lt.mp h2).2]
      have hg_bd : ‖(g (φ₂ i)).eval w‖ ≤ Real.exp (δ_gap * K (φ₂ i)) := by
        rw [hh_re (φ₂ i) w hwB] at hre_le
        have hlog := (div_le_iff₀ (hK_pos (φ₂ i))).mp hre_le
        have hgz_pos : 0 < ‖(g (φ₂ i)).eval w‖ := norm_pos_iff.mpr ((hZg (φ₂ i)).2.2.2.2.2 w hwB)
        calc ‖(g (φ₂ i)).eval w‖ = Real.exp (Real.log ‖(g (φ₂ i)).eval w‖) := (Real.exp_log hgz_pos).symm
          _ ≤ Real.exp (δ_gap * K (φ₂ i)) := Real.exp_le_exp.mpr hlog
      have hfac := congrArg (Polynomial.eval w) (hZg (φ₂ i)).2.2.2.2.1
      rw [eval_mul] at hfac
      change ‖(f (φ₁ (φ₂ i))).eval w‖ ≤ _
      rw [hfac, norm_mul]
      exact mul_le_mul ((hZg (φ₂ i)).2.2.2.1 w hwB) hg_bd (norm_nonneg _) (by positivity)
    -- Bound ‖b' (φ i) (mseq (φ₂ i))‖ via projector at z₁ + growth at z₁
    have hproj_z1 := hproj1 (S (φ i)) (b' (φ i)) (mseq (φ₂ i)) (hScard (φ i))
      (fun ℓ hℓ => Finset.le_max' (S (φ i)) ℓ hℓ)
      (mseq (φ₂ i)) (Finset.max'_mem (S (φ i)) (hSne (φ i)))
      z₁ (Set.mem_singleton z₁) ((2 * R) ^ q' * Real.exp (δ_gap * K (φ₂ i))) (by positivity) hf_cl₁_bd
    rw [eval_mul, eval_C, norm_mul] at hproj_z1
    have hphi_z1_ge : Real.exp ((r₁ - δ_gap) * K (φ₂ i)) < ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ := by
      have hlog : (r₁ - δ_gap) * K (φ₂ i) < Real.log ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ :=
        (lt_div_iff₀ (hK_pos (φ₂ i))).mp hgr_i
      have hpos : 0 < ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ := by
        by_contra h0
        push Not at h0
        have heq0 : ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [heq0, Real.log_zero] at hlog
        have : 0 < (r₁ - δ_gap) * K (φ₂ i) := by
          have : 0 < r₁ - δ_gap := by dsimp only [δ_gap]; linarith
          exact mul_pos this (hK_pos (φ₂ i))
        linarith
      calc Real.exp ((r₁ - δ_gap) * K (φ₂ i)) < Real.exp (Real.log ‖(phiHermC (mseq (φ₂ i))).eval z₁‖) :=
            Real.exp_lt_exp.mpr hlog
        _ = ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ := Real.exp_log hpos
    have hb_top : ‖b' (φ i) (mseq (φ₂ i))‖ ≤
        C_p1 * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * (2 * R) ^ q' *
          Real.exp ((2 * δ_gap - r₁) * K (φ₂ i)) := by
      have hm_le : (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) ≤ (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) := by
        apply pow_le_pow_left₀ (by positivity)
        have hsq : (K (φ₂ i)) ^ 2 = 2 * (mseq (φ₂ i) : ℝ) + 1 := kHerm_sq (mseq (φ₂ i))
        linarith [Nat.cast_nonneg (α := ℝ) (mseq (φ₂ i))]
      have h1 : ‖b' (φ i) (mseq (φ₂ i))‖ * Real.exp ((r₁ - δ_gap) * K (φ₂ i)) ≤
          C_p1 * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * ((2 * R) ^ q' * Real.exp (δ_gap * K (φ₂ i))) := by
        calc ‖b' (φ i) (mseq (φ₂ i))‖ * Real.exp ((r₁ - δ_gap) * K (φ₂ i))
            ≤ ‖b' (φ i) (mseq (φ₂ i))‖ * ‖(phiHermC (mseq (φ₂ i))).eval z₁‖ :=
              mul_le_mul_of_nonneg_left hphi_z1_ge.le (norm_nonneg _)
          _ ≤ C_p1 * (1 + (mseq (φ₂ i) : ℝ)) ^ (M - 1) * ((2 * R) ^ q' * Real.exp (δ_gap * K (φ₂ i))) := hproj_z1
          _ ≤ C_p1 * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * ((2 * R) ^ q' * Real.exp (δ_gap * K (φ₂ i))) := by gcongr
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((r₁ - δ_gap) * K (φ₂ i)))).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
      refine h2.trans_eq ?_
      have hexp : Real.exp (δ_gap * K (φ₂ i)) * Real.exp (-((r₁ - δ_gap) * K (φ₂ i))) =
          Real.exp ((2 * δ_gap - r₁) * K (φ₂ i)) := by rw [← Real.exp_add]; congr 1; ring
      calc C_p1 * (1 + K (φ₂ i) ^ 2) ^ (M - 1) * ((2 * R) ^ q' * Real.exp (δ_gap * K (φ₂ i))) *
              Real.exp (-((r₁ - δ_gap) * K (φ₂ i)))
          = C_p1 * (1 + K (φ₂ i) ^ 2) ^ (M - 1) * (2 * R) ^ q' *
              (Real.exp (δ_gap * K (φ₂ i)) * Real.exp (-((r₁ - δ_gap) * K (φ₂ i)))) := by ring
        _ = _ := by rw [hexp]
    -- Bound ‖phiHermC (mseq (φ₂ i)) z‖ on sphere x ρ via lem_3_1_upper
    have hznorm : ‖z‖ ≤ ρ_abs := by
      have hz1 : ‖z - (x : ℂ)‖ = ρ := mem_sphere_iff_norm.mp hz
      calc ‖z‖ = ‖(z - (x : ℂ)) + (x : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
        _ = ρ + |x| := by rw [hz1, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ρ_abs := by dsimp only [ρ_abs]; linarith
    have hzim : |z.im| ≤ ρ := by
      have hz1 : ‖z - (x : ℂ)‖ = ρ := mem_sphere_iff_norm.mp hz
      have him_eq : (z - (x : ℂ)).im = z.im := by simp
      rw [← him_eq]; exact (Complex.abs_im_le_norm _).trans_eq hz1
    have hphi_z : ‖(phiHermC (mseq (φ₂ i))).eval z‖ ≤ C_osc * Real.exp (K (φ₂ i) * ρ) :=
      (hosc (mseq (φ₂ i)) z hznorm).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hzim (hK_pos (φ₂ i)).le)) hC_osc.le)
    rw [eval_mul, eval_C, norm_mul]
    have hexp_comb : Real.exp ((2 * δ_gap - r₁) * K (φ₂ i)) * Real.exp (K (φ₂ i) * ρ) =
        Real.exp (-(δ_gap * K (φ₂ i))) * Real.exp (-(3 * δ_gap * K (φ₂ i))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [δ_gap]; ring
    have h3_le : Real.exp (-(3 * δ_gap * K (φ₂ i))) ≤ Real.exp (-(δ_gap * K (φ₂ i))) := by
      apply Real.exp_le_exp.mpr
      have : 0 < δ_gap * K (φ₂ i) := mul_pos hδ_gap (hK_pos (φ₂ i))
      linarith
    calc ‖b' (φ i) (mseq (φ₂ i))‖ * ‖(phiHermC (mseq (φ₂ i))).eval z‖
        ≤ (C_p1 * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1) * (2 * R) ^ q' *
            Real.exp ((2 * δ_gap - r₁) * K (φ₂ i))) * (C_osc * Real.exp (K (φ₂ i) * ρ)) :=
          mul_le_mul hb_top hphi_z (norm_nonneg _) (by positivity)
      _ = (C_osc * C_p1 * (2 * R) ^ q' * ((1 + (K (φ₂ i)) ^ 2) ^ (M - 1) *
            Real.exp (-(δ_gap * K (φ₂ i))))) * Real.exp (-(3 * δ_gap * K (φ₂ i))) := by
          calc _ = (C_osc * C_p1 * (2 * R) ^ q' * (1 + (K (φ₂ i)) ^ 2) ^ (M - 1)) *
                (Real.exp ((2 * δ_gap - r₁) * K (φ₂ i)) * Real.exp (K (φ₂ i) * ρ)) := by ring
            _ = _ := by rw [hexp_comb]; ring
      _ < 1 * Real.exp (-(3 * δ_gap * K (φ₂ i))) :=
          mul_lt_mul_of_pos_right hpref_i (Real.exp_pos _)
      _ = Real.exp (-(3 * δ_gap * K (φ₂ i))) := one_mul _
      _ ≤ Real.exp (-(δ_gap * K (φ₂ i))) := h3_le
      _ ≤ ‖(f (φ i)).eval z‖ := hlow_i z hz
  -- Apply polynomial_rouche on sphere x ρ and rescale back!
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [hrouche_ev] with i hi
  let m := (S (φ i)).max' (hSne (φ i))
  let Q' : Polynomial ℂ := f (φ i) - Polynomial.C (b' (φ i) m) * phiHermC m
  have hrouche : rootCountInBall (f (φ i)) (x : ℂ) ρ = rootCountInBall Q' (x : ℂ) ρ := by
    apply polynomial_rouche hρ_pos
    intro z hz
    have hdiff : Q'.eval z - (f (φ i)).eval z = -(Polynomial.C (b' (φ i) m) * phiHermC m).eval z := by
      simp [Q']
    rw [hdiff, norm_neg]
    exact hi z hz
  have hQ'_scale : Q' = Polynomial.C ((W (φ i) : ℂ)⁻¹) *
      ((∑ ℓ ∈ S (φ i), Polynomial.C (b (φ i) ℓ) * phiHermC ℓ) -
        Polynomial.C (b (φ i) m) * phiHermC m) := by
    dsimp only [Q', b']
    rw [hf_scaled (φ i), mul_sub, ← mul_assoc, ← map_mul, div_eq_inv_mul]
  dsimp only
  rw [← rootCountInBall_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hW_gt (φ i)).ne')),
    ← hQ'_scale]
  calc rootCountInBall Q' (x : ℂ) R'
      ≤ rootCountInBall Q' (x : ℂ) ρ := rootCountInBall_mono hR'ρ.le
    _ = rootCountInBall (f (φ i)) (x : ℂ) ρ := hrouche.symm
    _ ≤ rootCountInBall (f (φ i)) (x : ℂ) R := rootCountInBall_mono hρR.le
    _ ≤ q := hf_cnt' (φ i)

/-! ### 5. Expanding a low-degree polynomial in the `phiHermC` basis -/

lemma exists_phiHerm_expansion (p : Polynomial ℂ) :
    ∃ c : ℕ → ℂ, p = ∑ ℓ ∈ Finset.range (p.natDegree + 1), Polynomial.C (c ℓ) * phiHermC ℓ := by
  -- Strong induction on p.natDegree
  have hdeg : ∀ d : ℕ, ∀ p : Polynomial ℂ, p.natDegree ≤ d →
      ∃ c : ℕ → ℂ, p = ∑ ℓ ∈ Finset.range (d + 1), Polynomial.C (c ℓ) * phiHermC ℓ := by
    intro d
    induction d with
    | zero =>
      intro p hp
      have hphi0 : phiHermC 0 = Polynomial.C ((phiHerm 0).leadingCoeff : ℂ) := by
        have hdeg0 : (phiHerm 0).degree = (0 : WithBot ℕ) := phiHerm_degree 0
        have hnat0 : (phiHerm 0).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hdeg0
        have h1 : phiHerm 0 = Polynomial.C (phiHerm 0).leadingCoeff :=
          Polynomial.eq_C_of_natDegree_eq_zero hnat0 |> fun h => by
            rwa [Polynomial.leadingCoeff, hnat0]
        unfold phiHermC
        conv_lhs => rw [h1, Polynomial.map_C]
        rfl
      have hlc0 : ((phiHerm 0).leadingCoeff : ℂ) ≠ 0 := by
        have hdeg0 := phiHerm_degree 0
        have hne : phiHerm 0 ≠ 0 := fun h0 => by rw [h0, degree_zero] at hdeg0; exact WithBot.bot_ne_coe hdeg0
        exact Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne)
      have hp0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
      refine ⟨fun _ => p.coeff 0 / ((phiHerm 0).leadingCoeff : ℂ), ?_⟩
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, hphi0, ← map_mul]
      rw [div_mul_cancel₀ _ hlc0, ← hp0]
    | succ d ih =>
      intro p hp
      have hdeg_phi : (phiHermC (d + 1)).natDegree = d + 1 := by
        have h1 := phiHerm_degree (d + 1)
        have h2 : (phiHermC (d + 1)).degree = ((d + 1 : ℕ) : WithBot ℕ) := by
          unfold phiHermC
          rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, h1]
        exact Polynomial.natDegree_eq_of_degree_eq_some h2
      have hlc_ne : (phiHermC (d + 1)).leadingCoeff ≠ 0 := by
        have h1 := phiHerm_degree (d + 1)
        have hne : phiHerm (d + 1) ≠ 0 := fun h0 => by rw [h0, degree_zero] at h1; exact WithBot.bot_ne_coe h1
        have hneC : phiHermC (d + 1) ≠ 0 := fun h0 => hne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
          (by simpa [phiHermC] using h0))
        exact leadingCoeff_ne_zero.mpr hneC
      let a_top : ℂ := p.coeff (d + 1) / (phiHermC (d + 1)).leadingCoeff
      let q_rem : Polynomial ℂ := p - Polynomial.C a_top * phiHermC (d + 1)
      have hq_deg : q_rem.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        have hmg : d + 1 ≤ m := hm
        rcases eq_or_lt_of_le hmg with rfl | hgt
        · have hcoeff_phi : (phiHermC (d + 1)).coeff (d + 1) = (phiHermC (d + 1)).leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdeg_phi]
          dsimp only [q_rem, a_top]
          rw [coeff_sub, coeff_C_mul, hcoeff_phi, div_mul_cancel₀ _ hlc_ne, sub_self]
        · dsimp only [q_rem]
          rw [coeff_sub, coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_phi.trans_lt hgt),
            mul_zero, sub_zero]
      obtain ⟨c_rem, hc_rem⟩ := ih q_rem hq_deg
      refine ⟨fun ℓ => if ℓ = d + 1 then a_top else c_rem ℓ, ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hsum_eq : ∑ ℓ ∈ Finset.range (d + 1),
          Polynomial.C (if ℓ = d + 1 then a_top else c_rem ℓ) * phiHermC ℓ =
          ∑ ℓ ∈ Finset.range (d + 1), Polynomial.C (c_rem ℓ) * phiHermC ℓ := by
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hne : ℓ ≠ d + 1 := (Finset.mem_range.mp hℓ).ne
        simp [hne]
      rw [hsum_eq, ← hc_rem]
      dsimp only [q_rem]; ring
  exact hdeg p.natDegree p le_rfl

/-! ### 6. Theorem 1.4 and Corollary 1.5 -/

/-- **Theorem 1.4 (Real-center zero localization for sparse Hermite perturbations).** -/
theorem thm_1_4_hermite_local_proved
    (D : ℕ) (_hD : 1 ≤ D) (s : ℕ) (B : ℝ) (_hB : 0 ≤ B)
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
  -- Prove for each fixed j ∈ {1, ..., D}, then take max over j ≤ D!
  have hfor_j : ∀ j : ℕ, 1 ≤ j → j ≤ D →
      ∃ N_j : ℕ,
        ∀ (p : Polynomial ℂ) (r : ℕ),
          p.Monic → p.natDegree = r → j ≤ r → r ≤ D →
          j ≤ rootCountInClosedBall p (x : ℂ) R₀ →
          ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
            t ≤ s → StrictMono n →
            (∀ a : Fin t, N_j ≤ n a) → (∀ a : Fin t, r < n a) →
            j ≤ rootCountInBall
              (p + ∑ a : Fin t,
                Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ))
              (x : ℂ) R₁ := by
    intro j hj1 hjD
    by_contra hcontra
    push Not at hcontra
    -- For each i : ℕ, extract counterexample with all n_a ≥ i + D + 1
    have hseq : ∀ i : ℕ, ∃ (p : Polynomial ℂ) (r : ℕ) (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
        p.Monic ∧ p.natDegree = r ∧ j ≤ r ∧ r ≤ D ∧
        j ≤ rootCountInClosedBall p (x : ℂ) R₀ ∧
        t ≤ s ∧ StrictMono n ∧ (∀ a : Fin t, i + D + 1 ≤ n a) ∧ (∀ a : Fin t, r < n a) ∧
        rootCountInBall
          (p + ∑ a : Fin t, Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ))
          (x : ℂ) R₁ ≤ j - 1 := by
      intro i
      obtain ⟨p, r, hpm, hpd, hjr, hrD, hjcnt, t, n, c, hts, hn_mono, hn_ge, hn_gt, hlt⟩ :=
        hcontra (i + D + 1)
      exact ⟨p, r, t, n, c, hpm, hpd, hjr, hrD, hjcnt, hts, hn_mono, hn_ge, hn_gt, by omega⟩
    choose p r t n c hpm hpd hjr hrD hjcnt hts hn_mono hn_ge hn_gt hcnt_bad using hseq
    -- Step 1: Rewrite each added term c a * H_{n a} = (c a * RHerm (n a)) * phiHermC (n a),
    -- and collect active high degrees + low expansion of p into S₀ i ⊆ ℕ
    have hH_eq_phi : ∀ (k : ℕ), (physicistsHermite k).map (algebraMap ℝ ℂ) =
        Polynomial.C (RHerm k : ℂ) * phiHermC k := by
      intro k
      unfold phiHermC phiHerm
      rw [Polynomial.map_mul, Polynomial.map_C, ← mul_assoc, ← map_mul]
      have hmul : (RHerm k : ℂ) * (algebraMap ℝ ℂ) (RHerm k)⁻¹ = 1 := by
        change (RHerm k : ℂ) * (((RHerm k)⁻¹ : ℝ) : ℂ) = 1
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (RHerm_pos k).ne', Complex.ofReal_one]
      rw [hmul, map_one, one_mul]
    -- Induct on k ≤ s: delete up to k high modes using lem_3_3_single_mode!
    -- Even cleaner: prove by induction on t_fix : ℕ that if every i has `t_fix` high modes all → ∞,
    -- then along a subsequence p i has ≤ j - 1 roots in ball x R' for some R' > R₀!
    -- First pigeonhole on t i ∈ Fin (s + 1) to fix t_fix!
    obtain ⟨t_fin, ht_inf⟩ := Finite.exists_infinite_fiber
      (fun i : ℕ => (⟨t i, Nat.lt_succ_of_le (hts i)⟩ : Fin (s + 1)))
    have ht_step : ∀ N : ℕ, ∃ i > N, t i = t_fin.val := fun N => by
      obtain ⟨i, hi, hgt⟩ := (Set.infinite_coe_iff.mp ht_inf).exists_gt N
      exact ⟨i, hgt, congrArg Fin.val hi⟩
    choose next_t hnext_t_gt hnext_t_eq using ht_step
    let ψ₀ : ℕ → ℕ := Nat.rec (next_t 0) (fun _ prev => next_t prev)
    have hψ₀_mono : StrictMono ψ₀ := strictMono_nat_of_lt_succ fun k => hnext_t_gt (ψ₀ k)
    have hψ₀_t : ∀ i, t (ψ₀ i) = t_fin.val := by
      intro i; cases i with | zero => exact hnext_t_eq 0 | succ i => exact hnext_t_eq (ψ₀ i)
    -- For each i, express p (ψ₀ i) in phiHermC basis on range (D + 1)
    have hexp_p : ∀ i, ∃ c_lo : ℕ → ℂ,
        p (ψ₀ i) = ∑ ℓ ∈ Finset.range (D + 1), Polynomial.C (c_lo ℓ) * phiHermC ℓ := by
      intro i
      obtain ⟨c_lo, hc_lo⟩ := exists_phiHerm_expansion (p (ψ₀ i))
      refine ⟨fun ℓ => if ℓ ≤ r (ψ₀ i) then c_lo ℓ else 0, ?_⟩
      rw [hc_lo, hpd (ψ₀ i)]
      have hsub := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hrD (ψ₀ i))))
        (f := fun ℓ => Polynomial.C (if ℓ ≤ r (ψ₀ i) then c_lo ℓ else 0) * phiHermC ℓ)
        (fun ℓ _ hnot => by
          have hgt : ¬ ℓ ≤ r (ψ₀ i) := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          simp [hgt])
      rw [← hsub]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hle : ℓ ≤ r (ψ₀ i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      simp [hle]
    choose c_lo hc_lo using hexp_p
    -- Build finite high-degree set H_set i of cardinality t_fin.val, disjoint from range (D + 1)
    -- Using `Fin t_fin.val` via cast from `t (ψ₀ i) = t_fin.val`
    let deg_hi : ℕ → Fin t_fin.val → ℕ := fun i a => n (ψ₀ i) (Fin.cast (hψ₀_t i).symm a)
    let coef_hi : ℕ → Fin t_fin.val → ℂ := fun i a =>
      c (ψ₀ i) (Fin.cast (hψ₀_t i).symm a) * (RHerm (deg_hi i a) : ℂ)
    have hdeg_mono : ∀ i, StrictMono (deg_hi i) := fun i a b hab =>
      hn_mono (ψ₀ i) (by exact hab)
    have hdeg_ge : ∀ i a, ψ₀ i + D + 1 ≤ deg_hi i a := fun i a => hn_ge (ψ₀ i) _
    -- Inductive deletion of the top k modes (from k = t_fin.val down to 0) on shrinking radii
    -- ρ_k = R₀ + (R₁ - R₀) * (k + 1) / (t_fin.val + 1) > R₀!
    have hind : ∀ k : ℕ, k ≤ t_fin.val →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᶠ (i : ℕ) in atTop,
            rootCountInBall
              (p (ψ₀ (φ i)) +
                ∑ a ∈ Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - k),
                  Polynomial.C (coef_hi (φ i) a) * phiHermC (deg_hi (φ i) a))
              (x : ℂ) (R₀ + (R₁ - R₀) * ((t_fin.val - k + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ)) ≤ j - 1 := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨id, strictMono_id, Eventually.of_forall fun i => ?_⟩
        have hrad : R₀ + (R₁ - R₀) * ((t_fin.val - 0 + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ) = R₁ := by
          simp only [Nat.sub_zero]
          have hne : ((t_fin.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hrad]
        have hfilt : Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - 0) = Finset.univ := by
          ext a; simp
        rw [hfilt]
        simp only [id_eq]
        have hsum_eq :
            ∑ a : Fin t_fin.val, Polynomial.C (coef_hi i a) * phiHermC (deg_hi i a) =
            ∑ a : Fin (t (ψ₀ i)),
              Polynomial.C (c (ψ₀ i) a) * (physicistsHermite (n (ψ₀ i) a)).map (algebraMap ℝ ℂ) := by
          refine Finset.sum_equiv (finCongr (hψ₀_t i).symm) (fun _ => by simp) fun a _ => ?_
          dsimp only [coef_hi, deg_hi]
          rw [hH_eq_phi, map_mul, mul_assoc]
          rfl
        rw [hsum_eq]
        exact hcnt_bad (ψ₀ i)
      | succ k ih =>
        obtain ⟨φ_prev, hφ_prev_mono, hprev_ev⟩ := ih (Nat.le_of_succ_le hk)
        -- Apply lem_3_3_single_mode to delete the highest remaining index a_top = ⟨t_fin - 1 - k, _⟩!
        let rem_cnt : ℕ := t_fin.val - k
        have hrem_pos : 1 ≤ rem_cnt := by omega
        let a_top : Fin t_fin.val := ⟨rem_cnt - 1, by omega⟩
        let R_curr : ℝ := R₀ + (R₁ - R₀) * ((rem_cnt + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ)
        let R_next : ℝ := R₀ + (R₁ - R₀) * ((t_fin.val - (k + 1) + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ)
        have hR_next_pos : 0 < R_next := by
          dsimp only [R_next]
          have h1 : 0 < (R₁ - R₀) * ((t_fin.val - (k + 1) + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ) := by
            have : 0 < R₁ - R₀ := sub_pos.mpr hR
            positivity
          linarith
        have hR_lt : R_next < R_curr := by
          dsimp only [R_next, R_curr, rem_cnt]
          have hsub_lt : t_fin.val - (k + 1) + 1 < t_fin.val - k + 1 := by omega
          have hsub_ltR : ((t_fin.val - (k + 1) + 1 : ℕ) : ℝ) < ((t_fin.val - k + 1 : ℕ) : ℝ) := by
            exact_mod_cast hsub_lt
          have h1 : 0 < R₁ - R₀ := sub_pos.mpr hR
          have h2 : (0 : ℝ) < ((t_fin.val + 1 : ℕ) : ℝ) := by positivity
          have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsub_ltR h1) h2
          linarith
        -- Shift index so hprev_ev holds for ALL i ≥ 0
        obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp hprev_ev
        let ψ_sh : ℕ → ℕ := fun i => φ_prev (i + I₀)
        have hψ_sh_mono : StrictMono ψ_sh := hφ_prev_mono.comp (strictMono_id.add_const I₀)
        -- Build S_step i = range (D + 1) ∪ image (deg_hi (ψ_sh i)) {a | a.val < rem_cnt}
        let A_set : Finset (Fin t_fin.val) := Finset.univ.filter (fun a : Fin t_fin.val => a.val < rem_cnt)
        let S_step : ℕ → Finset ℕ := fun i => Finset.range (D + 1) ∪ A_set.image (deg_hi (ψ_sh i))
        have hS_ne : ∀ i, (S_step i).Nonempty := fun i =>
          ⟨0, Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.succ_pos D))⟩
        have hS_card : ∀ i, (S_step i).card ≤ D + 1 + s := fun i => by
          calc (S_step i).card ≤ (Finset.range (D + 1)).card + (A_set.image (deg_hi (ψ_sh i))).card :=
                Finset.card_union_le _ _
            _ ≤ (D + 1) + A_set.card := by
                rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _
            _ ≤ (D + 1) + t_fin.val := Nat.add_le_add_left ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)) _
            _ ≤ D + 1 + s := by have : t_fin.val ≤ s := Nat.lt_succ_iff.mp t_fin.isLt; omega
        -- Maximum element of S_step i is EXACTLY deg_hi (ψ_sh i) a_top!
        have hS_max : ∀ i, (S_step i).max' (hS_ne i) = deg_hi (ψ_sh i) a_top := by
          intro i
          apply le_antisymm
          · apply Finset.max'_le
            intro ℓ hℓ
            rcases Finset.mem_union.mp hℓ with hlo | hhi
            · have hleD : ℓ ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlo)
              have hge := hdeg_ge (ψ_sh i) a_top
              omega
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hhi
              have ha_lt : a.val < rem_cnt := (Finset.mem_filter.mp ha).2
              have ha_le : a ≤ a_top := Fin.le_def.mpr (by dsimp only [a_top]; omega)
              exact (hdeg_mono (ψ_sh i)).monotone ha_le
          · apply Finset.le_max'
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨a_top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [a_top]; omega⟩, rfl⟩)
        have hmax_lim : Tendsto (fun i => (S_step i).max' (hS_ne i)) atTop atTop := by
          simp_rw [hS_max]
          refine Filter.tendsto_atTop_mono (fun i => hdeg_ge (ψ_sh i) a_top) ?_
          have h1 : Tendsto (fun i => ψ₀ (ψ_sh i)) atTop atTop :=
            (hψ₀_mono.comp hψ_sh_mono).tendsto_atTop
          rw [Filter.tendsto_atTop] at h1 ⊢
          intro N
          exact (h1 N).mono fun i hi => by omega
        -- Define coefficient function b_step i ℓ matching p + ∑_{a ∈ A_set} coef_hi * phiHermC
        let b_step : ℕ → ℕ → ℂ := fun i ℓ =>
          if ℓ ≤ D then c_lo (ψ_sh i) ℓ
          else if h : ∃ a ∈ A_set, deg_hi (ψ_sh i) a = ℓ then
            coef_hi (ψ_sh i) (Classical.choose h)
          else 0
        have hsum_step : ∀ i,
            (∑ ℓ ∈ S_step i, Polynomial.C (b_step i ℓ) * phiHermC ℓ) =
            p (ψ₀ (ψ_sh i)) + ∑ a ∈ A_set, Polynomial.C (coef_hi (ψ_sh i) a) * phiHermC (deg_hi (ψ_sh i) a) := by
          intro i
          have hdisj : Disjoint (Finset.range (D + 1)) (A_set.image (deg_hi (ψ_sh i))) := by
            rw [Finset.disjoint_left]
            intro ℓ hlo hhi
            have h1 : ℓ ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlo)
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hhi
            have h2 := hdeg_ge (ψ_sh i) a
            omega
          dsimp only [S_step]
          rw [Finset.sum_union hdisj]
          congr 1
          · rw [hc_lo (ψ_sh i)]
            refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            have h1 : ℓ ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
            simp [b_step, h1]
          · rw [Finset.sum_image (fun a _ b _ h => (hdeg_mono (ψ_sh i)).injective h)]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hgt : ¬ deg_hi (ψ_sh i) a ≤ D := by have := hdeg_ge (ψ_sh i) a; omega
            have hex : ∃ a' ∈ A_set, deg_hi (ψ_sh i) a' = deg_hi (ψ_sh i) a := ⟨a, ha, rfl⟩
            have hch : Classical.choose hex = a :=
              (hdeg_mono (ψ_sh i)).injective (Classical.choose_spec hex).2
            simp only [b_step, ite_eq_right hgt, dite_eq_left hex, hch]
        -- Check nonvanishing of the sum (since p has degree r ≤ D and all high terms have degree > D,
        -- or if all high terms vanish it equals p which is monic ≠ 0!)
        have hf_step_ne : ∀ i, (∑ ℓ ∈ S_step i, Polynomial.C (b_step i ℓ) * phiHermC ℓ) ≠ 0 := by
          intro i h0
          -- Project onto degree r (ψ₀ (ψ_sh i)) via coeff or simply note: if ∑ = 0, then
          -- p = -∑_{a ∈ A_set} coef_hi * phiHermC (deg_hi a); look at the highest nonzero high term!
          -- Wait: if any coef_hi a ≠ 0, the max such deg_hi a > D gives a unique top-degree monomial!
          -- And if all coef_hi a = 0, then p = 0 contradicting p.Monic!
          rw [hsum_step i] at h0
          by_cases hall0 : ∀ a ∈ A_set, coef_hi (ψ_sh i) a = 0
          · have hsum0 : ∑ a ∈ A_set, Polynomial.C (coef_hi (ψ_sh i) a) * phiHermC (deg_hi (ψ_sh i) a) = 0 :=
              Finset.sum_eq_zero fun a ha => by simp [hall0 a ha]
            rw [hsum0, add_zero] at h0
            exact (hpm (ψ₀ (ψ_sh i))).ne_zero h0
          · push Not at hall0
            let B_nz := A_set.filter (fun a => coef_hi (ψ_sh i) a ≠ 0)
            have hBne : B_nz.Nonempty := by
              obtain ⟨a, ha, hne⟩ := hall0
              exact ⟨a, Finset.mem_filter.mpr ⟨ha, hne⟩⟩
            let a_max := B_nz.max' hBne
            have ha_max_mem : a_max ∈ B_nz := Finset.max'_mem B_nz hBne
            have ha_max_A : a_max ∈ A_set := (Finset.mem_filter.mp ha_max_mem).1
            have ha_max_ne : coef_hi (ψ_sh i) a_max ≠ 0 := (Finset.mem_filter.mp ha_max_mem).2
            let d_top : ℕ := deg_hi (ψ_sh i) a_max
            have hd_top_gt : D < d_top := by have := hdeg_ge (ψ_sh i) a_max; omega
            have hcoeff_top := congrArg (fun P : Polynomial ℂ => P.coeff d_top) h0
            rw [coeff_zero, coeff_add] at hcoeff_top
            have hp_zero : (p (ψ₀ (ψ_sh i))).coeff d_top = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpd]; have := hrD (ψ₀ (ψ_sh i)); omega)
            have hsum_coeff : (∑ a ∈ A_set, Polynomial.C (coef_hi (ψ_sh i) a) * phiHermC (deg_hi (ψ_sh i) a)).coeff d_top =
                coef_hi (ψ_sh i) a_max * (phiHermC d_top).coeff d_top := by
              change (Polynomial.lcoeff ℂ d_top) (∑ a ∈ A_set, _) = _
              rw [map_sum, Finset.sum_eq_single a_max]
              · simp [d_top]
              · intro a ha hane
                simp only [Polynomial.lcoeff_apply, coeff_C_mul]
                by_cases hc0 : coef_hi (ψ_sh i) a = 0
                · simp [hc0]
                · have haB : a ∈ B_nz := Finset.mem_filter.mpr ⟨ha, hc0⟩
                  have hlt : a < a_max := lt_of_le_of_ne (Finset.le_max' B_nz a haB) hane
                  have hdeg_lt : (phiHermC (deg_hi (ψ_sh i) a)).natDegree < d_top := by
                    have h1 := phiHerm_degree (deg_hi (ψ_sh i) a)
                    have h2 : (phiHermC (deg_hi (ψ_sh i) a)).degree = ((deg_hi (ψ_sh i) a : ℕ) : WithBot ℕ) := by
                      unfold phiHermC
                      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, h1]
                    rw [Polynomial.natDegree_eq_of_degree_eq_some h2]
                    exact hdeg_mono (ψ_sh i) hlt
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
              · intro hnot; exact (hnot ha_max_A).elim
            rw [hp_zero, zero_add, hsum_coeff] at hcoeff_top
            have hphi_top_ne : (phiHermC d_top).coeff d_top ≠ 0 := by
              have h1 := phiHerm_degree d_top
              have h2 : (phiHermC d_top).degree = (d_top : WithBot ℕ) := by
                unfold phiHermC
                rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, h1]
              have hnd : (phiHermC d_top).natDegree = d_top := Polynomial.natDegree_eq_of_degree_eq_some h2
              have hne : phiHermC d_top ≠ 0 := fun h => by rw [h, degree_zero] at h2; exact WithBot.bot_ne_coe h2
              conv_lhs => arg 2; rw [← hnd]
              exact leadingCoeff_ne_zero.mpr hne
            exact mul_ne_zero ha_max_ne hphi_top_ne hcoeff_top
        have hf_step_cnt : ∀ i, rootCountInBall (∑ ℓ ∈ S_step i, Polynomial.C (b_step i ℓ) * phiHermC ℓ)
            (x : ℂ) R_curr ≤ j - 1 := fun i => by
          rw [hsum_step i]
          exact hI₀ (i + I₀) (Nat.le_add_left I₀ i)
        -- Apply lem_3_3_single_mode!
        obtain ⟨τ, hτ_mono, hτ_ev⟩ := lem_3_3_single_mode hR_next_pos hR_lt (show 1 ≤ D + 1 + s by omega)
          hS_ne hS_card hmax_lim hf_step_ne hf_step_cnt
        refine ⟨ψ_sh ∘ τ, hψ_sh_mono.comp hτ_mono, ?_⟩
        filter_upwards [hτ_ev] with i hi
        have htop_coeff : b_step (τ i) ((S_step (τ i)).max' (hS_ne (τ i))) =
            coef_hi (ψ_sh (τ i)) a_top := by
          rw [hS_max (τ i)]
          have hgt : ¬ deg_hi (ψ_sh (τ i)) a_top ≤ D := by have := hdeg_ge (ψ_sh (τ i)) a_top; omega
          have hex : ∃ a' ∈ A_set, deg_hi (ψ_sh (τ i)) a' = deg_hi (ψ_sh (τ i)) a_top :=
            ⟨a_top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [a_top]; omega⟩, rfl⟩
          have hch : Classical.choose hex = a_top :=
            (hdeg_mono (ψ_sh (τ i))).injective (Classical.choose_spec hex).2
          simp only [b_step, ite_eq_right hgt, dite_eq_left hex, hch]
        have hdel_eq :
            (∑ ℓ ∈ S_step (τ i), Polynomial.C (b_step (τ i) ℓ) * phiHermC ℓ) -
              Polynomial.C (b_step (τ i) ((S_step (τ i)).max' (hS_ne (τ i)))) *
                phiHermC ((S_step (τ i)).max' (hS_ne (τ i))) =
            p (ψ₀ (ψ_sh (τ i))) +
              ∑ a ∈ Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - (k + 1)),
                Polynomial.C (coef_hi (ψ_sh (τ i)) a) * phiHermC (deg_hi (ψ_sh (τ i)) a) := by
          rw [hsum_step (τ i), htop_coeff, hS_max (τ i)]
          have hsplit_A : A_set = insert a_top
              (Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - (k + 1))) := by
            ext a
            simp only [A_set, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, a_top, rem_cnt]
            omega
          have hnotmem : a_top ∉ Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - (k + 1)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_top, rem_cnt]
            omega
          rw [hsplit_A, Finset.sum_insert hnotmem]
          ring
        change rootCountInBall
          (p (ψ₀ (ψ_sh (τ i))) +
            ∑ a ∈ Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - (k + 1)),
              Polynomial.C (coef_hi (ψ_sh (τ i)) a) * phiHermC (deg_hi (ψ_sh (τ i)) a))
          (x : ℂ) R_next ≤ j - 1
        rw [← hdel_eq]
        exact hi
    -- Apply hind at k = t_fin.val: remaining polynomial is p itself on radius > R₀!
    obtain ⟨φ_end, _, hend_ev⟩ := hind t_fin.val le_rfl
    obtain ⟨i, hi⟩ := hend_ev.exists
    have hempty : Finset.univ.filter (fun a : Fin t_fin.val => a.val < t_fin.val - t_fin.val) = ∅ := by
      ext a; simp
    rw [hempty, Finset.sum_empty, add_zero] at hi
    have hrad_gt : R₀ < R₀ + (R₁ - R₀) * ((t_fin.val - t_fin.val + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ) := by
      have : 0 < (R₁ - R₀) * ((t_fin.val - t_fin.val + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ) := by
        have h1 : 0 < R₁ - R₀ := sub_pos.mpr hR
        positivity
      linarith
    have hge_j : j ≤ rootCountInBall (p (ψ₀ (φ_end i))) (x : ℂ)
        (R₀ + (R₁ - R₀) * ((t_fin.val - t_fin.val + 1 : ℕ) : ℝ) / ((t_fin.val + 1 : ℕ) : ℝ)) :=
      (hjcnt (ψ₀ (φ_end i))).trans (rootCountInClosedBall_le_rootCountInBall hrad_gt)
    omega
  -- Take uniform max over 1 ≤ j ≤ D
  have hex_N : ∀ j : Fin (D + 1), ∃ N_j : ℕ,
      1 ≤ j.val →
        ∀ (p : Polynomial ℂ) (r : ℕ),
          p.Monic → p.natDegree = r → j.val ≤ r → r ≤ D →
          j.val ≤ rootCountInClosedBall p (x : ℂ) R₀ →
          ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
            t ≤ s → StrictMono n →
            (∀ a : Fin t, N_j ≤ n a) → (∀ a : Fin t, r < n a) →
            j.val ≤ rootCountInBall
              (p + ∑ a : Fin t,
                Polynomial.C (c a) * (physicistsHermite (n a)).map (algebraMap ℝ ℂ))
              (x : ℂ) R₁ := by
    intro j
    by_cases hj : 1 ≤ j.val
    · obtain ⟨N_j, hNj⟩ := hfor_j j.val hj (Nat.lt_succ_iff.mp j.isLt)
      exact ⟨N_j, fun _ => hNj⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose N_fin hN_fin using hex_N
  refine ⟨Finset.univ.sup N_fin, fun j hj1 hjD p r hpm hpd hjr hrD _ hjcnt t n c hts hn_mono hn_ge hn_gt => ?_⟩
  let jf : Fin (D + 1) := ⟨j, Nat.lt_succ_of_le hjD⟩
  exact hN_fin jf hj1 p r hpm hpd hjr hrD hjcnt t n c hts hn_mono
    (fun a => (Finset.le_sup (f := N_fin) (Finset.mem_univ jf)).trans (hn_ge a)) hn_gt

/-- **Corollary 1.5 (Localization around real zeros).** -/
theorem cor_1_5_real_zero_proved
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
  obtain ⟨N₀, hN₀⟩ := thm_1_4_hermite_local_proved D hD s B hB x₀ (ε / 2) ε (half_pos hε) (half_lt_self hε)
  refine ⟨N₀, fun p r hpm hpd hmr hrD hroots hmult t n c hts hn_mono hn_ge hn_gt => ?_⟩
  have hcl : m₀ ≤ rootCountInClosedBall p (x₀ : ℂ) (ε / 2) := by
    unfold rootCountInClosedBall
    have hcnt_eq : (p.roots.filter (fun z : ℂ => ‖z - (x₀ : ℂ)‖ ≤ ε / 2)).count (x₀ : ℂ) =
        p.rootMultiplicity (x₀ : ℂ) := by
      rw [Multiset.count_filter_of_pos (by simp [(half_pos hε).le]), Polynomial.count_roots]
    calc m₀ ≤ p.rootMultiplicity (x₀ : ℂ) := hmult
      _ = (p.roots.filter (fun z : ℂ => ‖z - (x₀ : ℂ)‖ ≤ ε / 2)).count (x₀ : ℂ) := hcnt_eq.symm
      _ ≤ (p.roots.filter (fun z : ℂ => ‖z - (x₀ : ℂ)‖ ≤ ε / 2)).card := Multiset.count_le_card _ _
  exact hN₀ m₀ hm₀ hmD p r hpm hpd hmr hrD hroots hcl t n c hts hn_mono hn_ge hn_gt

end SpechtDisk
