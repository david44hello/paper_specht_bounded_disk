module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.BochnerODEBounds
public import SpechtDisk.HermiteLocal

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

/-!
# Proof of Theorem 1.1 — Unified Bounded-Disk Theorem for Bochner Systems (Section 2)

Proves:
- **Lemma 2.1 (`lem_2_1_group_filter`)**: Group-filter persistence removing the top eigenvalue
  scale via `S_m = ∏_{j ∈ J} (I + λ_{ν_{m,j}}⁻¹ T)`, combining `annihilator_symbol_split`,
  `jet_ne_zero_of_ode`, `exp_upper_of_annihilator`, `cauchy_lower_of_jet_norm`,
  `holomorphic_log_compactness`, `spectral_projector_cauchy_bound`, `ratio_powers_tendsto`,
  `im_deriv_eq_zero_of_re_conj_symm`, `iter_bochnerOpC_no_const`, and `polynomial_rouche`;
- **Theorem 1.1 (`thm_1_1_bochner_disk_proved`)**: Iterated group-filtering to a fixed bounded
  block and final Rouché contradiction.
-/

noncomputable section

open Polynomial Metric Filter Complex Finset
open scoped Topology ComplexConjugate

namespace SpechtDisk

/-! ### 1. Basic properties of Bochner polynomial systems -/

lemma bochner_natDegree {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) : (e ℓ).natDegree = ℓ :=
  Polynomial.natDegree_eq_of_degree_eq_some (hsys.degree_eq ℓ)

lemma bochner_ne_zero {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) : e ℓ ≠ 0 := fun h0 => by
  have h := hsys.degree_eq ℓ
  rw [h0, degree_zero] at h
  exact WithBot.bot_ne_coe h

lemma bochner_map_degree {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) :
    ((e ℓ).map (algebraMap ℝ ℂ)).degree = (ℓ : WithBot ℕ) := by
  rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective, hsys.degree_eq ℓ]

lemma bochner_map_natDegree {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) :
    ((e ℓ).map (algebraMap ℝ ℂ)).natDegree = ℓ :=
  Polynomial.natDegree_eq_of_degree_eq_some (bochner_map_degree hsys ℓ)

lemma bochner_map_leadingCoeff {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) :
    ((e ℓ).map (algebraMap ℝ ℂ)).leadingCoeff = ((e ℓ).leadingCoeff : ℂ) := by
  rw [Polynomial.leadingCoeff, bochner_map_natDegree hsys ℓ, Polynomial.coeff_map, Polynomial.leadingCoeff,
    bochner_natDegree hsys ℓ]
  rfl

lemma bochner_leadingCoeff_ne_zero {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) :
    ((e ℓ).leadingCoeff : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr (bochner_ne_zero hsys ℓ))

lemma bochner_lam_strictMono {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) : StrictMono lam := by
  obtain ⟨c, hc, hgap⟩ := hsys.spectral_gap
  exact strictMono_nat_of_lt_succ fun ℓ => by linarith [hgap ℓ]

lemma bochner_lam_linear_lower {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, lam 0 + c * (ℓ : ℝ) ≤ lam ℓ := by
  obtain ⟨c, hc, hgap⟩ := hsys.spectral_gap
  refine ⟨c, hc, fun ℓ => ?_⟩
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h := hgap ℓ
    push_cast
    linarith

lemma bochner_lam_nonneg {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (ℓ : ℕ) : 0 ≤ lam ℓ := by
  obtain ⟨c, hc, hlin⟩ := bochner_lam_linear_lower hsys
  have h1 := hlin ℓ
  have h0 := hsys.lam_zero_nonneg
  nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]

lemma bochner_lam_tendsto_atTop {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) : Tendsto lam atTop atTop := by
  obtain ⟨c, hc, hlin⟩ := bochner_lam_linear_lower hsys
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - lam 0) / c)
  refine Filter.eventually_atTop.mpr ⟨N, fun ℓ hℓ => ?_⟩
  have h1 := hlin ℓ
  have h2 : (N : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h3 := (div_lt_iff₀ hc).mp hN
  nlinarith

lemma bochner_lam_gap {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≠ ℓ₂ → c ≤ |lam ℓ₁ - lam ℓ₂| := by
  obtain ⟨c, hc, hgap⟩ := hsys.spectral_gap
  have hdiff : ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ → c ≤ lam ℓ₂ - lam ℓ₁ := by
    intro ℓ₁ ℓ₂ hlt
    have h1 : lam (ℓ₁ + 1) ≤ lam ℓ₂ := (bochner_lam_strictMono hsys).monotone hlt
    linarith [hgap ℓ₁]
  refine ⟨c, hc, fun ℓ₁ ℓ₂ hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hdiff ℓ₁ ℓ₂ hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have h := hdiff ℓ₂ ℓ₁ hgt
    rw [abs_of_pos (by linarith)]; linarith

/-- Any finite Bochner sum with a nonzero coefficient at `d` and all nonzero coefficients at
degrees `≤ d` has exact degree `d`, and in particular is nonzero. -/
lemma bochner_sum_coeff_top {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (S : Finset ℕ) (a : ℕ → ℂ)
    {d : ℕ} (hd : d ∈ S) (hmax : ∀ ℓ ∈ S, a ℓ ≠ 0 → ℓ ≤ d) :
    (∑ ℓ ∈ S, Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).coeff d =
      a d * ((e d).leadingCoeff : ℂ) := by
  change (Polynomial.lcoeff ℂ d) (∑ ℓ ∈ S, _) = _
  rw [map_sum, Finset.sum_eq_single d]
  · simp only [Polynomial.lcoeff_apply, coeff_C_mul]
    rw [← bochner_map_leadingCoeff hsys d, Polynomial.leadingCoeff, bochner_map_natDegree hsys d]
  · intro ℓ hℓ hne
    simp only [Polynomial.lcoeff_apply, coeff_C_mul]
    by_cases ha0 : a ℓ = 0
    · simp [ha0]
    · have hlt : ℓ < d := lt_of_le_of_ne (hmax ℓ hℓ ha0) hne
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [bochner_map_natDegree hsys ℓ]; exact hlt),
        mul_zero]
  · intro hnot; exact (hnot hd).elim

lemma bochner_sum_ne_zero {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (S : Finset ℕ) (a : ℕ → ℂ)
    (hne : ∃ ℓ ∈ S, a ℓ ≠ 0) :
    (∑ ℓ ∈ S, Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ)) ≠ 0 ∧
    ∀ ℓ₀ ∈ S, a ℓ₀ ≠ 0 →
      ℓ₀ ≤ (∑ ℓ ∈ S, Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).natDegree := by
  classical
  let S' : Finset ℕ := S.filter (fun ℓ => a ℓ ≠ 0)
  have hS'ne : S'.Nonempty := by
    obtain ⟨ℓ, hℓ, ha⟩ := hne
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, ha⟩⟩
  let d : ℕ := S'.max' hS'ne
  have hd_mem' : d ∈ S' := Finset.max'_mem S' hS'ne
  have hd_mem : d ∈ S := (Finset.mem_filter.mp hd_mem').1
  have hd_ne : a d ≠ 0 := (Finset.mem_filter.mp hd_mem').2
  have hmax : ∀ ℓ ∈ S, a ℓ ≠ 0 → ℓ ≤ d := fun ℓ hℓ ha =>
    Finset.le_max' S' ℓ (Finset.mem_filter.mpr ⟨hℓ, ha⟩)
  have hcoeff_ne : (∑ ℓ ∈ S, Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).coeff d ≠ 0 := by
    rw [bochner_sum_coeff_top hsys S a hd_mem hmax]
    exact mul_ne_zero hd_ne (bochner_leadingCoeff_ne_zero hsys d)
  constructor
  · intro h0; rw [h0, coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  · intro ℓ₀ hℓ₀ ha₀
    have hle_d : ℓ₀ ≤ d := hmax ℓ₀ hℓ₀ ha₀
    have hd_le : d ≤ (∑ ℓ ∈ S, Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    exact hle_d.trans hd_le

/-! ### 2. Monic root-bounded polynomials expanded in a Bochner basis -/

lemma monic_coeff_bound_of_roots_le {B : ℝ} (hB : 0 ≤ B) :
    ∀ (p : Polynomial ℂ), p.Monic → (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
      ∀ k : ℕ, ‖p.coeff k‖ ≤ (1 + B) ^ p.natDegree := by
  intro p hp hroots
  have hsp := (IsAlgClosed.splits p).eq_prod_roots
  rw [hp.leadingCoeff, map_one, one_mul] at hsp
  have hdeg : p.roots.card = p.natDegree := IsAlgClosed.splits p |>.natDegree_eq_card_roots.symm
  -- Prove by induction on any multiset `s : Multiset ℂ` with all elements in `{|z| ≤ B}`
  have hms : ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ B) →
      ∀ k : ℕ, ‖((s.map (fun z => Polynomial.X - Polynomial.C z)).prod).coeff k‖ ≤ (1 + B) ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _ k
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Polynomial.coeff_one, hk]
    | cons a s ih =>
      intro hs k
      have ha : ‖a‖ ≤ B := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ z ∈ s, ‖z‖ ≤ B := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      let P : Polynomial ℂ := (s.map (fun z => Polynomial.X - Polynomial.C z)).prod
      have hsub : (Polynomial.X - Polynomial.C a) * P = Polynomial.X * P - Polynomial.C a * P := by ring
      rw [hsub, coeff_sub, coeff_C_mul]
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
        calc ‖a‖ * ‖P.coeff 0‖ ≤ B * (1 + B) ^ s.card :=
              mul_le_mul ha (ih hs' 0) (norm_nonneg _) hB
          _ ≤ (1 + B) * (1 + B) ^ s.card := by nlinarith [pow_nonneg (by linarith : 0 ≤ 1 + B) s.card]
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        calc ‖P.coeff k - a * P.coeff (k + 1)‖
            ≤ ‖P.coeff k‖ + ‖a * P.coeff (k + 1)‖ := norm_sub_le _ _
          _ = ‖P.coeff k‖ + ‖a‖ * ‖P.coeff (k + 1)‖ := by rw [norm_mul]
          _ ≤ (1 + B) ^ s.card + B * (1 + B) ^ s.card :=
              add_le_add (ih hs' k) (mul_le_mul ha (ih hs' (k + 1)) (norm_nonneg _) hB)
          _ = (1 + B) * (1 + B) ^ s.card := by ring
  intro k
  rw [← hdeg]
  conv_lhs => rw [hsp]
  exact hms p.roots (fun z hz => hroots z ((Polynomial.mem_roots hp.ne_zero).mp hz)) k

/-- Uniformly bounded expansion of a monic polynomial of degree `r ≤ D` with roots in `{|z| ≤ B}`
in the Bochner basis `{e_0, ..., e_r}`. -/
lemma exists_bochner_expansion_bound {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam) (D : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → r ≤ D → (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        ∃ a : ℕ → ℂ,
          p = ∑ ℓ ∈ Finset.range (r + 1), Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ) ∧
          a r = ((e r).leadingCoeff : ℂ)⁻¹ ∧
          ∀ ℓ ≤ r, ‖a ℓ‖ ≤ C_B := by
  -- Induction on d : ℕ: if q.natDegree ≤ d and ∀ k, ‖q.coeff k‖ ≤ M, then q expands in {e_0..e_d}
  -- with ‖a ℓ‖ ≤ C_d * M and a d = q.coeff d / (e d).leadingCoeff!
  have hind : ∀ d : ℕ, ∃ C_d : ℝ, 0 ≤ C_d ∧
      ∀ (q : Polynomial ℂ) (M : ℝ), 0 ≤ M → q.natDegree ≤ d → (∀ k, ‖q.coeff k‖ ≤ M) →
        ∃ a : ℕ → ℂ,
          q = ∑ ℓ ∈ Finset.range (d + 1), Polynomial.C (a ℓ) * (e ℓ).map (algebraMap ℝ ℂ) ∧
          a d = q.coeff d / ((e d).leadingCoeff : ℂ) ∧
          ∀ ℓ ≤ d, ‖a ℓ‖ ≤ C_d * M := by
    intro d
    induction d with
    | zero =>
      let lc0 : ℂ := ((e 0).leadingCoeff : ℂ)
      have hlc0 : lc0 ≠ 0 := bochner_leadingCoeff_ne_zero hsys 0
      have he0 : (e 0).map (algebraMap ℝ ℂ) = Polynomial.C lc0 := by
        have hnd : ((e 0).map (algebraMap ℝ ℂ)).natDegree = 0 := bochner_map_natDegree hsys 0
        have h1 := Polynomial.eq_C_of_natDegree_eq_zero hnd
        dsimp only [lc0]
        rw [← bochner_map_leadingCoeff hsys 0, Polynomial.leadingCoeff, hnd]
        exact h1
      refine ⟨‖lc0‖⁻¹, inv_nonneg.mpr (norm_nonneg _), fun q M hM hq hMbd => ?_⟩
      refine ⟨fun _ => q.coeff 0 / lc0, ?_, rfl, fun ℓ hℓ => ?_⟩
      · have hq0 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, he0, ← map_mul,
          div_mul_cancel₀ _ hlc0, ← hq0]
      · rw [norm_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hMbd 0) (inv_nonneg.mpr (norm_nonneg _))
    | succ d ih =>
      obtain ⟨C_d, hCd0, hCd⟩ := ih
      let lc : ℂ := ((e (d + 1)).leadingCoeff : ℂ)
      have hlc : lc ≠ 0 := bochner_leadingCoeff_ne_zero hsys (d + 1)
      let E_max : ℝ := ∑ k ∈ Finset.range (d + 2), ‖((e (d + 1)).map (algebraMap ℝ ℂ)).coeff k‖
      have hEmax0 : 0 ≤ E_max := Finset.sum_nonneg fun k _ => norm_nonneg _
      have hE_le : ∀ k : ℕ, ‖((e (d + 1)).map (algebraMap ℝ ℂ)).coeff k‖ ≤ E_max := fun k => by
        by_cases hk : k < d + 2
        · exact Finset.single_le_sum (f := fun t => ‖((e (d + 1)).map (algebraMap ℝ ℂ)).coeff t‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [bochner_map_natDegree hsys (d + 1)]; omega),
            norm_zero]
          exact hEmax0
      let C_new : ℝ := max (‖lc‖⁻¹) (C_d * (1 + ‖lc‖⁻¹ * E_max))
      refine ⟨C_new, le_trans (inv_nonneg.mpr (norm_nonneg _)) (le_max_left _ _),
        fun q M hM hq hMbd => ?_⟩
      let a_top : ℂ := q.coeff (d + 1) / lc
      let q_rem : Polynomial ℂ := q - Polynomial.C a_top * (e (d + 1)).map (algebraMap ℝ ℂ)
      have hdeg_e : ((e (d + 1)).map (algebraMap ℝ ℂ)).natDegree = d + 1 := bochner_map_natDegree hsys (d + 1)
      have hqrem_deg : q_rem.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have hge : d + 1 ≤ k := hk
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have hcoeff_e : ((e (d + 1)).map (algebraMap ℝ ℂ)).coeff (d + 1) = lc := by
            dsimp only [lc]
            rw [← bochner_map_leadingCoeff hsys (d + 1), Polynomial.leadingCoeff, hdeg_e]
          dsimp only [q_rem, a_top]
          rw [coeff_sub, coeff_C_mul, hcoeff_e, div_mul_cancel₀ _ hlc, sub_self]
        · dsimp only [q_rem]
          rw [coeff_sub, coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_e.trans_lt hgt),
            mul_zero, sub_zero]
      have ha_top_bd : ‖a_top‖ ≤ ‖lc‖⁻¹ * M := by
        dsimp only [a_top]; rw [norm_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hMbd (d + 1)) (inv_nonneg.mpr (norm_nonneg _))
      have hqrem_bd : ∀ k, ‖q_rem.coeff k‖ ≤ (1 + ‖lc‖⁻¹ * E_max) * M := fun k => by
        dsimp only [q_rem]
        rw [coeff_sub, coeff_C_mul]
        calc ‖q.coeff k - a_top * ((e (d + 1)).map (algebraMap ℝ ℂ)).coeff k‖
            ≤ ‖q.coeff k‖ + ‖a_top‖ * ‖((e (d + 1)).map (algebraMap ℝ ℂ)).coeff k‖ := by
              simpa [norm_mul] using norm_sub_le (q.coeff k) (a_top * ((e (d + 1)).map (algebraMap ℝ ℂ)).coeff k)
          _ ≤ M + (‖lc‖⁻¹ * M) * E_max :=
              add_le_add (hMbd k) (mul_le_mul ha_top_bd (hE_le k) (norm_nonneg _) (by positivity))
          _ = (1 + ‖lc‖⁻¹ * E_max) * M := by ring
      obtain ⟨a_rem, hqrem_eq, _, ha_rem_bd⟩ := hCd q_rem ((1 + ‖lc‖⁻¹ * E_max) * M) (by positivity) hqrem_deg hqrem_bd
      refine ⟨fun ℓ => if ℓ = d + 1 then a_top else a_rem ℓ, ?_, by simp [a_top, lc], fun ℓ hℓ => ?_⟩
      · rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        have hsum : ∑ ℓ ∈ Finset.range (d + 1),
            Polynomial.C (if ℓ = d + 1 then a_top else a_rem ℓ) * (e ℓ).map (algebraMap ℝ ℂ) =
            ∑ ℓ ∈ Finset.range (d + 1), Polynomial.C (a_rem ℓ) * (e ℓ).map (algebraMap ℝ ℂ) := by
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          have hne : ℓ ≠ d + 1 := (Finset.mem_range.mp hℓ).ne
          simp [hne]
        rw [hsum, ← hqrem_eq]; dsimp only [q_rem]; ring
      · by_cases htop : ℓ = d + 1
        · subst htop; simp only [↓reduceIte]
          exact ha_top_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
        · simp only [htop, ↓reduceIte]
          have hle : ℓ ≤ d := by omega
          calc ‖a_rem ℓ‖ ≤ C_d * ((1 + ‖lc‖⁻¹ * E_max) * M) := ha_rem_bd ℓ hle
            _ = (C_d * (1 + ‖lc‖⁻¹ * E_max)) * M := by ring
            _ ≤ C_new * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
  choose C_d hCd0 hCd using hind
  let C_tot : ℝ := (∑ d ∈ Finset.range (D + 1), C_d d) * (1 + B) ^ D
  refine ⟨C_tot, mul_nonneg (Finset.sum_nonneg fun d _ => hCd0 d) (by positivity), fun p r hp hdeg hrD hroots => ?_⟩
  have hMbd : ∀ k, ‖p.coeff k‖ ≤ (1 + B) ^ D := fun k => by
    have h1 := monic_coeff_bound_of_roots_le hB p hp hroots k
    rw [hdeg] at h1
    exact h1.trans (pow_le_pow_right₀ (by linarith) hrD)
  obtain ⟨a, ha_eq, ha_top, ha_bd⟩ := hCd r p ((1 + B) ^ D) (by positivity) hdeg.le hMbd
  refine ⟨a, ha_eq, ?_, fun ℓ hℓ => ?_⟩
  · rw [ha_top, ← hdeg, Polynomial.coeff_natDegree, hp.leadingCoeff, one_div]
  · have hC_le : C_d r ≤ ∑ d ∈ Finset.range (D + 1), C_d d :=
      Finset.single_le_sum (fun d _ => hCd0 d) (Finset.mem_range.mpr (by omega))
    exact (ha_bd ℓ hℓ).trans (mul_le_mul_of_nonneg_right hC_le (by positivity))

/-! ### 3. Group-filter operator expansion in powers of `bochnerOpC` -/

lemma applyPolyOp_one_mul_bochner (A B₁ : Polynomial ℝ) (β : List ℂ) (c : ℂ) :
    ∃ α : ℕ → ℂ,
      (∀ k, ‖α k‖ ≤ (List.map (fun b : ℂ => 1 + ‖b‖) β).prod) ∧
      ∀ p : Polynomial ℂ,
        applyPolyOp A B₁ (List.map (fun b : ℂ => ((1 : ℂ), b * c)) β) p =
          p + ∑ k ∈ Finset.Icc 1 β.length,
            Polynomial.C (α k * c ^ k) * (bochnerOpC A B₁)^[k] p := by
  induction β with
  | nil =>
    refine ⟨fun _ => 0, fun _ => by simp, fun p => by simp [applyPolyOp]⟩
  | cons b l ih =>
    obtain ⟨α, hα_bd, hα_eq⟩ := ih
    let P_l : ℝ := (List.map (fun x : ℂ => 1 + ‖x‖) l).prod
    have hPl_ge1 : 1 ≤ P_l := by
      dsimp only [P_l]
      clear hα_bd hα_eq α
      induction l with
      | nil => simp
      | cons x xs ihs =>
        simp only [List.map_cons, List.prod_cons]
        have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
        nlinarith
    let α' : ℕ → ℂ := fun k =>
      (if k = 1 then b else 0) +
      (if 1 ≤ k ∧ k ≤ l.length then α k else 0) +
      (if 2 ≤ k ∧ k ≤ l.length + 1 then b * α (k - 1) else 0)
    refine ⟨α', fun k => ?_, fun p => ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      change ‖α' k‖ ≤ (1 + ‖b‖) * P_l
      dsimp only [α']
      by_cases hk1 : k = 1
      · subst hk1
        have hnot2 : ¬ (2 ≤ 1 ∧ 1 ≤ l.length + 1) := by omega
        simp only [↓reduceIte, hnot2, add_zero]
        by_cases hl : 1 ≤ l.length
        · have h1 : 1 ≤ 1 ∧ 1 ≤ l.length := ⟨le_rfl, hl⟩
          simp only [h1]
          calc ‖b + α 1‖ ≤ ‖b‖ + ‖α 1‖ := norm_add_le _ _
            _ ≤ ‖b‖ * P_l + P_l := add_le_add (by nlinarith [norm_nonneg b]) (hα_bd 1)
            _ = (1 + ‖b‖) * P_l := by ring
        · have h1 : ¬ (1 ≤ 1 ∧ 1 ≤ l.length) := by omega
          simp only [h1, ↓reduceIte, add_zero]
          nlinarith [norm_nonneg b]
      · simp only [hk1, ↓reduceIte, zero_add]
        have h1 : ‖if 1 ≤ k ∧ k ≤ l.length then α k else 0‖ ≤ P_l := by
          split_ifs
          · exact hα_bd k
          · rw [norm_zero]; linarith
        have h2 : ‖if 2 ≤ k ∧ k ≤ l.length + 1 then b * α (k - 1) else 0‖ ≤ ‖b‖ * P_l := by
          split_ifs
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hα_bd (k - 1)) (norm_nonneg b)
          · rw [norm_zero]; positivity
        calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
          _ ≤ P_l + ‖b‖ * P_l := add_le_add h1 h2
          _ = (1 + ‖b‖) * P_l := by ring
    · simp only [List.map_cons, List.length_cons, applyPolyOp, hα_eq p, map_one, one_mul,
        bochnerOpC_add, bochnerOpC_sum, bochnerOpC_C_mul, mul_add, Finset.mul_sum]
      -- Expand LHS = p + [b*c*T^1 p + ∑_{1..l} α k c^k T^k p + ∑_{1..l} b*α k c^(k+1) T^(k+1) p]
      have h1 :
          ∑ k ∈ Finset.Icc 1 (l.length + 1),
            Polynomial.C ((if k = 1 then b else 0) * c ^ k) * (bochnerOpC A B₁)^[k] p =
          Polynomial.C (b * c) * bochnerOpC A B₁ p := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hne; simp [hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos _⟩)
      have h2 :
          ∑ k ∈ Finset.Icc 1 (l.length + 1),
            Polynomial.C ((if 1 ≤ k ∧ k ≤ l.length then α k else 0) * c ^ k) * (bochnerOpC A B₁)^[k] p =
          ∑ k ∈ Finset.Icc 1 l.length,
            Polynomial.C (α k * c ^ k) * (bochnerOpC A B₁)^[k] p := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ _))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_Icc.mp hk
          simp [hk'.1, hk'.2]
        · intro k hk hnot
          have hk' := Finset.mem_Icc.mp hk
          have hgt : ¬ (1 ≤ k ∧ k ≤ l.length) := fun h => hnot (Finset.mem_Icc.mpr h)
          simp [hgt]
      have h3 :
          ∑ k ∈ Finset.Icc 1 (l.length + 1),
            Polynomial.C ((if 2 ≤ k ∧ k ≤ l.length + 1 then b * α (k - 1) else 0) * c ^ k) * (bochnerOpC A B₁)^[k] p =
          ∑ k ∈ Finset.Icc 1 l.length,
            Polynomial.C (b * c) * (Polynomial.C (α k * c ^ k) * bochnerOpC A B₁ ((bochnerOpC A B₁)^[k] p)) := by
        have hIcc_eq : Finset.Icc 2 (l.length + 1) = (Finset.Icc 1 l.length).image (· + 1) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_image]
          constructor
          · intro ⟨h2, hle⟩; exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨t, ⟨h1, hle⟩, rfl⟩; omega
        have hsub : Finset.Icc 2 (l.length + 1) ⊆ Finset.Icc 1 (l.length + 1) :=
          Finset.Icc_subset_Icc_left (by omega)
        rw [← Finset.sum_subset hsub]
        · rw [hIcc_eq, Finset.sum_image (fun _ _ _ _ h => Nat.succ_injective h)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_Icc.mp hk
          have hcond : 2 ≤ k + 1 ∧ k + 1 ≤ l.length + 1 := ⟨by omega, by omega⟩
          simp only [Nat.succ_eq_add_one, hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, Function.iterate_succ_apply']
          have hrew : b * α k * c ^ (k + 1) = (b * c) * (α k * c ^ k) := by rw [pow_succ]; ring
          rw [hrew, map_mul, mul_assoc]
        · intro k hk hnot
          have hcond : ¬ (2 ≤ k ∧ k ≤ l.length + 1) := fun h => hnot (Finset.mem_Icc.mpr h)
          simp [hcond]
      have hsplit_rhs :
          ∑ k ∈ Finset.Icc 1 (l.length + 1), Polynomial.C (α' k * c ^ k) * (bochnerOpC A B₁)^[k] p =
          (∑ k ∈ Finset.Icc 1 (l.length + 1),
            Polynomial.C ((if k = 1 then b else 0) * c ^ k) * (bochnerOpC A B₁)^[k] p) +
          (∑ k ∈ Finset.Icc 1 (l.length + 1),
            Polynomial.C ((if 1 ≤ k ∧ k ≤ l.length then α k else 0) * c ^ k) * (bochnerOpC A B₁)^[k] p) +
          (∑ k ∈ Finset.Icc 1 (l.length + 1),
            Polynomial.C ((if 2 ≤ k ∧ k ≤ l.length + 1 then b * α (k - 1) else 0) * c ^ k) * (bochnerOpC A B₁)^[k] p) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [α']
        simp only [add_mul, map_add]
      rw [hsplit_rhs, h1, h2, h3]
      ring

private lemma list_map_toList_prod {α β : Type*} [CommMonoid β] (s : Finset α) (g : α → β) :
    (s.toList.map g).prod = ∏ i ∈ s, g i := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma finset_sum_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1.add h2

private lemma finset_prod_tendsto {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun m => ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using h1.mul h2

/-! ### 4. Lemma 2.1: Group-filter persistence -/

/-- **Lemma 2.1 (Group-filter persistence).**
Given a sequence of Bochner sums `f_m = ∑_{j : Fin M} a_{m,j} e_{ν_{m,j}}` (`M ≥ 1`, `r ≥ 1`)
with strictly increasing indices `ν m`, nonzero coefficients `a m j`, fixed active index `r`,
diverging top eigenvalue `lam (ν m (M - 1)) → ∞`, and at most `r - 1` zeros on every fixed disk
eventually, there exist a subsequence `φ` and a nonempty subset `J ⊆ Fin M` of top-scale modes
such that:
(a) `r` stays outside `J`,
(b) every removed index `i ∈ J` has `lam (ν (φ m) i) → ∞` (and `lam (ν (φ m) i) > 0`),
(c) the filtered polynomials `S_m (f (φ m))` still have at most `r - 1` zeros on every fixed disk
    eventually. -/
theorem lem_2_1_group_filter
    {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam)
    {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M)
    (ν : ℕ → Fin M → ℕ) (a : ℕ → Fin M → ℂ)
    (hν_mono : ∀ m, StrictMono (ν m))
    (ha_ne : ∀ m j, a m j ≠ 0)
    (hr_mem : ∀ m, ∃ j : Fin M, ν m j = r)
    (hΛ_lim : Tendsto (fun m => lam (ν m ⟨M - 1, by omega⟩)) atTop atTop)
    (hcnt : ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ (m : ℕ) in atTop,
        rootCountInBall (∑ j : Fin M, Polynomial.C (a m j) * (e (ν m j)).map (algebraMap ℝ ℂ)) 0 ρ ≤ r - 1) :
    ∃ (φ : ℕ → ℕ) (J : Finset (Fin M)),
      StrictMono φ ∧ J.Nonempty ∧
      (∀ m, ∃ j : Fin M, j ∉ J ∧ ν (φ m) j = r) ∧
      (∀ i ∈ J, (∀ m, 0 < lam (ν (φ m) i)) ∧ Tendsto (fun m => lam (ν (φ m) i)) atTop atTop) ∧
      (∀ ρ : ℝ, 0 < ρ →
        ∀ᶠ (m : ℕ) in atTop,
          rootCountInBall
            (∑ j ∈ Finset.univ \ J,
              Polynomial.C (a (φ m) j *
                ∏ i ∈ J, (1 - (lam (ν (φ m) j) : ℂ) / (lam (ν (φ m) i) : ℂ))) *
              (e (ν (φ m) j)).map (algebraMap ℝ ℂ)) 0 ρ ≤ r - 1) := by
  classical
  -- Pre-step: extract subsequence with constant position j* for r, and convergent ratios γ_j ∈ [0, 1]
  choose j_pos hj_pos using hr_mem
  obtain ⟨j_star, hj_inf⟩ := Finite.exists_infinite_fiber j_pos
  have hj_step : ∀ N : ℕ, ∃ m > N, j_pos m = j_star := fun N => by
    obtain ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hj_inf).exists_gt N
    exact ⟨m, hgt, hm⟩
  choose next_j hnext_j_gt hnext_j_eq using hj_step
  let ψ₁ : ℕ → ℕ := Nat.rec (next_j 0) (fun _ prev => next_j prev)
  have hψ₁_mono : StrictMono ψ₁ := strictMono_nat_of_lt_succ fun k => hnext_j_gt (ψ₁ k)
  have hψ₁_r : ∀ m, ν (ψ₁ m) j_star = r := by
    intro m
    have h : j_pos (ψ₁ m) = j_star := by
      cases m with
      | zero => exact hnext_j_eq 0
      | succ m => exact hnext_j_eq (ψ₁ m)
    rw [← h]; exact hj_pos (ψ₁ m)
  -- Shift so Λ_m = lam (ν (ψ₁ m) (M - 1)) ≥ 1 for all m
  have hΛ₁_lim : Tendsto (fun m => lam (ν (ψ₁ m) ⟨M - 1, by omega⟩)) atTop atTop :=
    hΛ_lim.comp hψ₁_mono.tendsto_atTop
  obtain ⟨m₀_1, hm₀_1⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hΛ₁_lim) 1)
  let ψ₂ : ℕ → ℕ := fun m => ψ₁ (m + m₀_1)
  have hψ₂_mono : StrictMono ψ₂ := hψ₁_mono.comp (strictMono_id.add_const m₀_1)
  have hΛ₂_ge1 : ∀ m, 1 ≤ lam (ν (ψ₂ m) ⟨M - 1, by omega⟩) := fun m => hm₀_1 (m + m₀_1) (Nat.le_add_left _ _)
  have hΛ₂_lim : Tendsto (fun m => lam (ν (ψ₂ m) ⟨M - 1, by omega⟩)) atTop atTop :=
    hΛ_lim.comp hψ₂_mono.tendsto_atTop
  -- Extract convergent subsequence of normalized eigenvalue ratios in [0, 1]^M
  let ratio : ℕ → Fin M → ℝ := fun m j =>
    lam (ν (ψ₂ m) j) / lam (ν (ψ₂ m) ⟨M - 1, by omega⟩)
  have hratio_mem : ∀ m, ratio m ∈ Set.pi Set.univ (fun _ : Fin M => Set.Icc (0 : ℝ) 1) := by
    intro m j _
    have hΛpos : 0 < lam (ν (ψ₂ m) ⟨M - 1, by omega⟩) := by linarith [hΛ₂_ge1 m]
    have hle_max : ν (ψ₂ m) j ≤ ν (ψ₂ m) ⟨M - 1, by omega⟩ :=
      (hν_mono (ψ₂ m)).monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
    have hlam_le : lam (ν (ψ₂ m) j) ≤ lam (ν (ψ₂ m) ⟨M - 1, by omega⟩) :=
      (bochner_lam_strictMono hsys).monotone hle_max
    exact ⟨div_nonneg (bochner_lam_nonneg hsys _) hΛpos.le, (div_le_one hΛpos).mpr hlam_le⟩
  have hcomp_Icc : IsCompact (Set.pi Set.univ (fun _ : Fin M => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨γ₀, hγ₀_mem, ψ₃, hψ₃_mono, hγ_tendsto⟩ := hcomp_Icc.tendsto_subseq hratio_mem
  have hγ_lim : ∀ j : Fin M, Tendsto (fun m => ratio (ψ₃ m) j) atTop (𝓝 (γ₀ j)) := fun j =>
    (continuous_apply j).continuousAt.tendsto.comp hγ_tendsto
  -- Identify J = {j | γ₀ j > 0}
  let J : Finset (Fin M) := Finset.univ.filter (fun j : Fin M => 0 < γ₀ j)
  have htop_γ : γ₀ ⟨M - 1, by omega⟩ = 1 := by
    have hconst : (fun m => ratio (ψ₃ m) ⟨M - 1, by omega⟩) = fun _ => (1 : ℝ) := by
      ext m; dsimp only [ratio]
      exact div_self (by linarith [hΛ₂_ge1 (ψ₃ m)])
    have hlim1 := hγ_lim ⟨M - 1, by omega⟩
    rw [hconst] at hlim1
    exact tendsto_nhds_unique hlim1 tendsto_const_nhds
  have hJ_ne : J.Nonempty := ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
  have hjstar_γ : γ₀ j_star = 0 := by
    have hlim0 : Tendsto (fun m => ratio (ψ₃ m) j_star) atTop (𝓝 0) := by
      have heq : (fun m => ratio (ψ₃ m) j_star) =
          fun m => lam r / lam (ν (ψ₂ (ψ₃ m)) ⟨M - 1, by omega⟩) := by
        ext m; dsimp only [ratio, ψ₂]; rw [hψ₁_r]
      rw [heq]
      exact tendsto_const_nhds.div_atTop (hΛ₂_lim.comp hψ₃_mono.tendsto_atTop)
    exact tendsto_nhds_unique (hγ_lim j_star) hlim0
  have hjstar_notJ : j_star ∉ J := by
    simp [J, hjstar_γ]
  -- For every i ∈ J, lam (ν (ψ₂ (ψ₃ m)) i) → ∞
  have hJ_lim_raw : ∀ i ∈ J, Tendsto (fun m => lam (ν (ψ₂ (ψ₃ m)) i)) atTop atTop := by
    intro i hi
    have hγi : 0 < γ₀ i := (Finset.mem_filter.mp hi).2
    have hprod := (hγ_lim i).pos_mul_atTop hγi (hΛ₂_lim.comp hψ₃_mono.tendsto_atTop)
    refine hprod.congr fun m => ?_
    dsimp only [ratio]
    exact div_mul_cancel₀ _ (by linarith [hΛ₂_ge1 (ψ₃ m)])
  -- Shift past m₀_2 so lam > 0 for all i ∈ J
  have hJ_ev_pos : ∀ᶠ (m : ℕ) in atTop, ∀ i ∈ J, 0 < lam (ν (ψ₂ (ψ₃ m)) i) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact ((Filter.tendsto_atTop.mp (hJ_lim_raw i hi)) 1).mono fun m hm => by linarith
  obtain ⟨m₀_2, hm₀_2⟩ := Filter.eventually_atTop.mp hJ_ev_pos
  let φ : ℕ → ℕ := fun m => ψ₂ (ψ₃ (m + m₀_2))
  have hφ_mono : StrictMono φ := hψ₂_mono.comp (hψ₃_mono.comp (strictMono_id.add_const m₀_2))
  have hφ_r : ∀ m, ν (φ m) j_star = r := fun m => hψ₁_r _
  have hJ_pos : ∀ i ∈ J, ∀ m, 0 < lam (ν (φ m) i) := fun i hi m => hm₀_2 (m + m₀_2) (Nat.le_add_left _ _) i hi
  have hJ_lim : ∀ i ∈ J, Tendsto (fun m => lam (ν (φ m) i)) atTop atTop := fun i hi =>
    (hJ_lim_raw i hi).comp (strictMono_id.add_const m₀_2).tendsto_atTop
  -- Return φ and J; only (c) remains!
  refine ⟨φ, J, hφ_mono, hJ_ne, fun m => ⟨j_star, hjstar_notJ, hφ_r m⟩,
    fun i hi => ⟨hJ_pos i hi, hJ_lim i hi⟩, ?_⟩
  -- Prove (c) by contradiction!
  intro ρ₀ hρ₀
  by_contra hcontra
  rw [Filter.not_eventually] at hcontra
  -- Extract subsequence τ where filtered polynomial has ≥ r zeros in ball 0 ρ₀ for ALL m
  have hstep_τ : ∀ N : ℕ, ∃ m > N,
      r ≤ rootCountInBall
        (∑ j ∈ Finset.univ \ J,
          Polynomial.C (a (φ m) j *
            ∏ i ∈ J, (1 - (lam (ν (φ m) j) : ℂ) / (lam (ν (φ m) i) : ℂ))) *
          (e (ν (φ m) j)).map (algebraMap ℝ ℂ)) 0 ρ₀ := fun N => by
    obtain ⟨m, hm, hgt⟩ := (Filter.frequently_atTop.mp hcontra) (N + 1)
    exact ⟨m, by omega, by omega⟩
  choose next_τ hnext_τ_gt hnext_τ_ge using hstep_τ
  let τ : ℕ → ℕ := Nat.rec (next_τ 0) (fun _ prev => next_τ prev)
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k => hnext_τ_gt (τ k)
  let σ : ℕ → ℕ := φ ∘ τ
  have hσ_mono : StrictMono σ := hφ_mono.comp hτ_mono
  -- Pick real ordinary point x₀ ∈ (a_int, b_int) where A(x₀) > 0, and disk G = ball x₀ R_* ⊃ closedBall 0 ρ₀
  obtain ⟨a_int, b_int, hab, hA_pos_int⟩ := hsys.pos_interval
  let x₀ : ℝ := (a_int + b_int) / 2
  have hx₀_int : a_int < x₀ ∧ x₀ < b_int := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  have hAx₀_pos : 0 < A.eval x₀ := hA_pos_int x₀ hx₀_int.1 hx₀_int.2
  have hAx₀_ne : (A.map (algebraMap ℝ ℂ)).eval (x₀ : ℂ) ≠ 0 := by
    have hval : (A.map (algebraMap ℝ ℂ)).eval (x₀ : ℂ) = ((A.eval x₀ : ℝ) : ℂ) := by
      rw [Polynomial.eval_map]
      simpa [Polynomial.eval₂_id] using (Polynomial.hom_eval₂ A (RingHom.id ℝ) (algebraMap ℝ ℂ) x₀).symm
    rw [hval]
    exact Complex.ofReal_ne_zero.mpr hAx₀_pos.ne'
  let R_star : ℝ := |x₀| + ρ₀ + 2
  have hR_star : 0 < R_star := by dsimp only [R_star]; positivity
  -- On ball x₀ R_star ⊆ ball 0 (|x₀| + R_star), f_m has ≤ r - 1 zeros for all m ≥ m₀_3
  have hcnt_G_ev : ∀ᶠ (m : ℕ) in atTop,
      rootCountInBall
        (∑ j : Fin M, Polynomial.C (a (σ m) j) * (e (ν (σ m) j)).map (algebraMap ℝ ℂ))
        (x₀ : ℂ) R_star ≤ r - 1 := by
    have h1 := hσ_mono.tendsto_atTop.eventually (hcnt (|x₀| + R_star) (by positivity))
    refine h1.mono fun m hm => le_trans ?_ hm
    unfold rootCountInBall
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro z
    simp only [Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rw [sub_zero]
      calc ‖z‖ = ‖(z - (x₀ : ℂ)) + (x₀ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (x₀ : ℂ)‖ + ‖(x₀ : ℂ)‖ := norm_add_le _ _
        _ = ‖z - (x₀ : ℂ)‖ + |x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < |x₀| + R_star := by linarith
    · exact Nat.zero_le _
    · exact le_rfl
  obtain ⟨m₀_3, hm₀_3⟩ := Filter.eventually_atTop.mp hcnt_G_ev
  let π : ℕ → ℕ := fun m => σ (m + m₀_3)
  have hπ_mono : StrictMono π := hσ_mono.comp (strictMono_id.add_const m₀_3)
  -- Define core sequences along π:
  let f₀ : ℕ → Polynomial ℂ := fun m =>
    ∑ j : Fin M, Polynomial.C (a (π m) j) * (e (ν (π m) j)).map (algebraMap ℝ ℂ)
  let Λ : ℕ → ℝ := fun m => lam (ν (π m) ⟨M - 1, by omega⟩)
  let K : ℕ → ℝ := fun m => Real.sqrt (Λ m)
  have hΛ_ge1 : ∀ m, 1 ≤ Λ m := fun m => hΛ₂_ge1 _
  have hK_ge1 : ∀ m, 1 ≤ K m := fun m => by
    dsimp only [K]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hΛ_ge1 m)
  have hK_pos : ∀ m, 0 < K m := fun m => by linarith [hK_ge1 m]
  have hK_sq : ∀ m, (K m) ^ 2 = Λ m := fun m => Real.sq_sqrt (by linarith [hΛ_ge1 m])
  have hΛ_tendsto : Tendsto Λ atTop atTop := hΛ_lim.comp hπ_mono.tendsto_atTop
  have hK_tendsto : Tendsto K atTop atTop := Real.tendsto_sqrt_atTop.comp hΛ_tendsto
  let γ_seq : ℕ → Fin M → ℝ := fun m j => lam (ν (π m) j) / Λ m
  have hγ_seq_mem : ∀ m j, 0 ≤ γ_seq m j ∧ γ_seq m j ≤ 1 := fun m j => hratio_mem _ j trivial
  have hγ_seq_lim : ∀ j : Fin M, Tendsto (fun m => γ_seq m j) atTop (𝓝 (γ₀ j)) := fun j =>
    (hγ_lim j).comp ((strictMono_id.add_const m₀_2).comp (hτ_mono.comp (strictMono_id.add_const m₀_3))).tendsto_atTop
  have hJ_pos_π : ∀ i ∈ J, ∀ m, 0 < lam (ν (π m) i) := fun i hi m => hJ_pos i hi _
  have hJ_lim_π : ∀ i ∈ J, Tendsto (fun m => lam (ν (π m) i)) atTop atTop := fun i hi =>
    (hJ_lim i hi).comp (hτ_mono.comp (strictMono_id.add_const m₀_3)).tendsto_atTop
  -- Group-filter operator S_m := applyPolyOp A B₁ (J.toList.map (1, (lam (ν (π m) i))⁻¹))
  let S_ops : ℕ → List (ℂ × ℂ) := fun m =>
    List.map (fun i : Fin M => ((1 : ℂ), ((lam (ν (π m) i) : ℂ))⁻¹)) J.toList
  have hS_action : ∀ m, applyPolyOp A B₁ (S_ops m) (f₀ m) =
      ∑ j ∈ Finset.univ \ J,
        Polynomial.C (a (π m) j *
          ∏ i ∈ J, (1 - (lam (ν (π m) j) : ℂ) / (lam (ν (π m) i) : ℂ))) *
        (e (ν (π m) j)).map (algebraMap ℝ ℂ) := by
    intro m
    dsimp only [f₀]
    rw [applyPolyOp_sum]
    have heach : ∀ j : Fin M,
        applyPolyOp A B₁ (S_ops m) (Polynomial.C (a (π m) j) * (e (ν (π m) j)).map (algebraMap ℝ ℂ)) =
        Polynomial.C (a (π m) j * ∏ i ∈ J, (1 - (lam (ν (π m) j) : ℂ) / (lam (ν (π m) i) : ℂ))) *
          (e (ν (π m) j)).map (algebraMap ℝ ℂ) := by
      intro j
      rw [applyPolyOp_C_mul, applyPolyOp_eigen A B₁ (S_ops m) _ (lam (ν (π m) j) : ℂ) (bochnerOpC_eigen hsys _),
        ← mul_assoc, ← map_mul]
      congr 2
      have hprod : (List.map (fun f : ℂ × ℂ => f.1 - f.2 * (lam (ν (π m) j) : ℂ)) (S_ops m)).prod =
          ∏ i ∈ J, (1 - (lam (ν (π m) j) : ℂ) / (lam (ν (π m) i) : ℂ)) := by
        dsimp only [S_ops]
        rw [List.map_map, list_map_toList_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Function.comp_apply, div_eq_inv_mul]
      rw [hprod]
    simp_rw [heach]
    rw [← Finset.sum_subset (Finset.sdiff_subset (s := Finset.univ) (t := J))]
    intro j _ hnot
    have hjJ : j ∈ J := by simpa [Finset.mem_sdiff] using hnot
    have hprod0 : ∏ i ∈ J, (1 - (lam (ν (π m) j) : ℂ) / (lam (ν (π m) i) : ℂ)) = 0 :=
      Finset.prod_eq_zero hjJ (by
        rw [div_self (Complex.ofReal_ne_zero.mpr (hJ_pos_π j hjJ m).ne'), sub_self])
    simp [hprod0]
  have hS_cnt_ge : ∀ m, r ≤ rootCountInBall (applyPolyOp A B₁ (S_ops m) (f₀ m)) 0 ρ₀ := by
    intro m
    rw [hS_action m]
    have hτ_all : ∀ k, r ≤ rootCountInBall
        (∑ j ∈ Finset.univ \ J,
          Polynomial.C (a (φ (τ k)) j *
            ∏ i ∈ J, (1 - (lam (ν (φ (τ k)) j) : ℂ) / (lam (ν (φ (τ k)) i) : ℂ))) *
          (e (ν (φ (τ k)) j)).map (algebraMap ℝ ℂ)) 0 ρ₀ := by
      intro k
      cases k with
      | zero => exact hnext_τ_ge 0
      | succ k => exact hnext_τ_ge (τ k)
    exact hτ_all (m + m₀_3)
  have hf₀_cnt : ∀ m, rootCountInBall (f₀ m) (x₀ : ℂ) R_star ≤ r - 1 := fun m =>
    hm₀_3 (m + m₀_3) (Nat.le_add_left _ _)
  -- Step 1: Annihilator L_m kills f₀ m, jet nonvanishing, and positive-scalar normalization f̃ m!
  let L_ops : ℕ → List (ℂ × ℂ) := fun m =>
    List.map (fun g : ℝ => ((g : ℂ), ((K m : ℂ) ^ 2)⁻¹)) (List.ofFn (γ_seq m))
  have hL_kills : ∀ m, applyPolyOp A B₁ (L_ops m) (f₀ m) = 0 := by
    intro m
    dsimp only [f₀]
    rw [applyPolyOp_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [applyPolyOp_C_mul, applyPolyOp_eigen A B₁ (L_ops m) _ (lam (ν (π m) j) : ℂ) (bochnerOpC_eigen hsys _)]
    have hprod0 : (List.map (fun f : ℂ × ℂ => f.1 - f.2 * (lam (ν (π m) j) : ℂ)) (L_ops m)).prod = 0 := by
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨((γ_seq m j : ℂ), ((K m : ℂ) ^ 2)⁻¹), ?_, ?_⟩
      · dsimp only [L_ops]
        rw [List.mem_map]
        exact ⟨γ_seq m j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
      · have hK2 : (K m : ℂ) ^ 2 = (Λ m : ℂ) := by exact_mod_cast hK_sq m
        have hΛ0 : (Λ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hΛ_ge1 m])
        dsimp only [γ_seq]
        rw [hK2, Complex.ofReal_div]
        field_simp [hΛ0]
        ring
    simp [hprod0]
  have hf₀_ne : ∀ m, f₀ m ≠ 0 := fun m => by
    let S_img : Finset ℕ := Finset.univ.image (ν (π m))
    have hsum_eq : f₀ m = ∑ ℓ ∈ S_img,
        Polynomial.C (if h : ∃ j : Fin M, ν (π m) j = ℓ then a (π m) (Classical.choose h) else 0) *
          (e ℓ).map (algebraMap ℝ ℂ) := by
      dsimp only [f₀, S_img]
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => (hν_mono (π m)).injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hex : ∃ j' : Fin M, ν (π m) j' = ν (π m) j := ⟨j, rfl⟩
      have hch : Classical.choose hex = j := (hν_mono (π m)).injective (Classical.choose_spec hex)
      simp only [dite_eq_left hex, hch]
    rw [hsum_eq]
    refine (bochner_sum_ne_zero hsys S_img _ ⟨ν (π m) j_star,
      Finset.mem_image.mpr ⟨j_star, Finset.mem_univ _, rfl⟩, ?_⟩).1
    have hex : ∃ j' : Fin M, ν (π m) j' = ν (π m) j_star := ⟨j_star, rfl⟩
    have hch : Classical.choose hex = j_star := (hν_mono (π m)).injective (Classical.choose_spec hex)
    simp only [dite_eq_left hex, hch]
    exact ha_ne (π m) j_star
  -- Jet nonvanishing of f₀ m at x₀ via annihilator_symbol_split + jet_ne_zero_of_ode
  let b : ℕ := 2 * M
  have hb_pos : 0 < b := by omega
  have hjet_ne : ∀ m, ∃ j : Fin b, (Polynomial.derivative^[j.val] (f₀ m)).eval (x₀ : ℂ) ≠ 0 := by
    intro m
    obtain ⟨_, _, hsplit⟩ := annihilator_symbol_split A B₁ M (isCompact_singleton (x := (x₀ : ℂ)))
    obtain ⟨R_rem, _, hReq⟩ := hsplit (List.ofFn (γ_seq m)) (K m) (List.length_ofFn)
      (fun g hg => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg; exact hγ_seq_mem m j) (hK_ge1 m)
    have hode_m := hReq (f₀ m)
    rw [hL_kills m] at hode_m
    -- Rewrite hode_m in the form (A_C ^ M) * f^(b) + ∑_{l < b} C_l * f^(l) = 0
    let A_C : Polynomial ℂ := A.map (algebraMap ℝ ℂ)
    let C_coeff : ℕ → Polynomial ℂ := fun l =>
      (if l % 2 = 0 then
        Polynomial.C ((elemSymm (List.ofFn (γ_seq m)) (M - l / 2) : ℂ) * ((K m : ℂ) ^ (b - l))) * A_C ^ (l / 2)
      else 0) +
      Polynomial.C ((K m : ℂ) ^ (b - 1 - l)) * R_rem l
    have hode_std : A_C ^ M * (Polynomial.derivative^[b] (f₀ m)) +
        ∑ l ∈ Finset.range b, C_coeff l * (Polynomial.derivative^[l] (f₀ m)) = 0 := by
      have hK0 : (K m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hK_pos m).ne'
      have hmul := congrArg (fun P : Polynomial ℂ => Polynomial.C ((K m : ℂ) ^ b) * P) hode_m.symm
      rw [mul_zero, mul_add] at hmul
      -- Split first sum into M term + range M
      rw [Finset.sum_range_succ, mul_add] at hmul
      have hlead : Polynomial.C ((K m : ℂ) ^ b) *
          (Polynomial.C ((elemSymm (List.ofFn (γ_seq m)) (M - M) : ℂ) * ((K m : ℂ) ^ (2 * M))⁻¹) *
            A_C ^ M * Polynomial.derivative^[2 * M] (f₀ m)) =
          A_C ^ M * Polynomial.derivative^[b] (f₀ m) := by
        rw [Nat.sub_self, elemSymm_zero, Complex.ofReal_one, one_mul, ← mul_assoc, ← mul_assoc, ← map_mul]
        dsimp only [b]
        rw [mul_inv_cancel₀ (pow_ne_zero _ hK0), map_one, one_mul]
      have hlow1 : Polynomial.C ((K m : ℂ) ^ b) *
          ∑ k ∈ Finset.range M,
            Polynomial.C ((elemSymm (List.ofFn (γ_seq m)) (M - k) : ℂ) * ((K m : ℂ) ^ (2 * k))⁻¹) *
              A_C ^ k * Polynomial.derivative^[2 * k] (f₀ m) =
          ∑ l ∈ Finset.range b,
            (if l % 2 = 0 then
              Polynomial.C ((elemSymm (List.ofFn (γ_seq m)) (M - l / 2) : ℂ) * ((K m : ℂ) ^ (b - l))) * A_C ^ (l / 2)
            else 0) * Polynomial.derivative^[l] (f₀ m) := by
        rw [Finset.mul_sum]
        have hsum2 : ∀ (n : ℕ) (F : ℕ → Polynomial ℂ),
            ∑ l ∈ Finset.range (2 * n), F l = ∑ k ∈ Finset.range n, (F (2 * k) + F (2 * k + 1)) := by
          intro n F
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              ihn, Finset.sum_range_succ]; abel
        dsimp only [b]
        rw [hsum2 M]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkM : k < M := Finset.mem_range.mp hk
        have hev : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
        have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        simp only [hev, hodd, hdiv, ↓reduceIte, zero_mul, add_zero]
        rw [← mul_assoc, ← mul_assoc, ← map_mul]
        congr 2; congr 1
        have hpow : (K m : ℂ) ^ (2 * M) * ((K m : ℂ) ^ (2 * k))⁻¹ = (K m : ℂ) ^ (2 * M - 2 * k) := by
          have hadd : 2 * M = (2 * M - 2 * k) + 2 * k := by omega
          conv_lhs => rw [hadd, pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK0), mul_one]
        rw [← hpow]; ring
      have hlow2 : Polynomial.C ((K m : ℂ) ^ b) *
          (Polynomial.C ((K m : ℂ)⁻¹) * ∑ l ∈ Finset.range b,
            R_rem l * Polynomial.C (((K m : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] (f₀ m)) =
          ∑ l ∈ Finset.range b,
            (Polynomial.C ((K m : ℂ) ^ (b - 1 - l)) * R_rem l) * Polynomial.derivative^[l] (f₀ m) := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlb : l < b := Finset.mem_range.mp hl
        have hpow : (K m : ℂ) ^ b * ((K m : ℂ)⁻¹) * ((K m : ℂ) ^ l)⁻¹ = (K m : ℂ) ^ (b - 1 - l) := by
          have hadd : b = (b - 1 - l) + l + 1 := by omega
          conv_lhs => rw [hadd, pow_succ, pow_add]
          field_simp [hK0]
        calc Polynomial.C ((K m : ℂ) ^ b) * Polynomial.C ((K m : ℂ)⁻¹) *
              (R_rem l * Polynomial.C (((K m : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] (f₀ m))
            = Polynomial.C ((K m : ℂ) ^ b * ((K m : ℂ)⁻¹) * ((K m : ℂ) ^ l)⁻¹) *
                R_rem l * Polynomial.derivative^[l] (f₀ m) := by simp only [map_mul]; ring
          _ = (Polynomial.C ((K m : ℂ) ^ (b - 1 - l)) * R_rem l) * Polynomial.derivative^[l] (f₀ m) := by
              rw [hpow]
      dsimp only [C_coeff]
      have hsum_add : ∑ l ∈ Finset.range b,
          ((if l % 2 = 0 then
            Polynomial.C ((elemSymm (List.ofFn (γ_seq m)) (M - l / 2) : ℂ) * ((K m : ℂ) ^ (b - l))) * A_C ^ (l / 2)
          else 0) + Polynomial.C ((K m : ℂ) ^ (b - 1 - l)) * R_rem l) * Polynomial.derivative^[l] (f₀ m) =
          (∑ l ∈ Finset.range b,
            (if l % 2 = 0 then
              Polynomial.C ((elemSymm (List.ofFn (γ_seq m)) (M - l / 2) : ℂ) * ((K m : ℂ) ^ (b - l))) * A_C ^ (l / 2)
            else 0) * Polynomial.derivative^[l] (f₀ m)) +
          (∑ l ∈ Finset.range b,
            (Polynomial.C ((K m : ℂ) ^ (b - 1 - l)) * R_rem l) * Polynomial.derivative^[l] (f₀ m)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => add_mul _ _ _
      rw [hsum_add, ← hlow1, ← hlow2, ← hlead]
      linear_combination hmul
    exact jet_ne_zero_of_ode (hf₀_ne m) (by rw [eval_pow]; exact pow_ne_zero M hAx₀_ne) hode_std
  -- Normalize f₀ m by s_m = max_{j < b} ‖f₀_m^(j)(x₀)‖ / K_m^j > 0
  have hex_jmax : ∀ m, ∃ j₀ : Fin b,
      0 < ‖(Polynomial.derivative^[j₀.val] (f₀ m)).eval (x₀ : ℂ)‖ / (K m) ^ j₀.val ∧
      ∀ j : Fin b,
        ‖(Polynomial.derivative^[j.val] (f₀ m)).eval (x₀ : ℂ)‖ / (K m) ^ j.val ≤
          ‖(Polynomial.derivative^[j₀.val] (f₀ m)).eval (x₀ : ℂ)‖ / (K m) ^ j₀.val := by
    intro m
    have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin b))
      (fun j : Fin b => ‖(Polynomial.derivative^[j.val] (f₀ m)).eval (x₀ : ℂ)‖ / (K m) ^ j.val) hne
    obtain ⟨j₁, hj₁⟩ := hjet_ne m
    have hpos1 : 0 < ‖(Polynomial.derivative^[j₁.val] (f₀ m)).eval (x₀ : ℂ)‖ / (K m) ^ j₁.val :=
      div_pos (norm_pos_iff.mpr hj₁) (pow_pos (hK_pos m) _)
    exact ⟨j₀, hpos1.trans_le (hj₀max j₁ (Finset.mem_univ _)), fun j => hj₀max j (Finset.mem_univ _)⟩
  choose j_max hjmax_pos hjmax_le using hex_jmax
  let s_scale : ℕ → ℝ := fun m =>
    ‖(Polynomial.derivative^[(j_max m).val] (f₀ m)).eval (x₀ : ℂ)‖ / (K m) ^ (j_max m).val
  have hs_pos : ∀ m, 0 < s_scale m := hjmax_pos
  let f : ℕ → Polynomial ℂ := fun m => Polynomial.C ((s_scale m : ℂ)⁻¹) * f₀ m
  have hf_ne : ∀ m, f m ≠ 0 := fun m =>
    mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos m).ne'))) (hf₀_ne m)
  have hf_cnt : ∀ m, rootCountInBall (f m) (x₀ : ℂ) R_star ≤ r - 1 := fun m => by
    rw [rootCountInBall_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos m).ne'))]
    exact hf₀_cnt m
  have hL_kills_f : ∀ m, applyPolyOp A B₁ (L_ops m) (f m) = 0 := fun m => by
    dsimp only [f]; rw [applyPolyOp_C_mul, hL_kills m, mul_zero]
  have hf_jet_le : ∀ m, ∀ j < b, ‖(Polynomial.derivative^[j] (f m)).eval (x₀ : ℂ)‖ ≤ (K m) ^ j := by
    intro m j hj
    dsimp only [f]
    rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hs_pos m)]
    have h1 := hjmax_le m ⟨j, hj⟩
    have h2 : ‖(Polynomial.derivative^[j] (f₀ m)).eval (x₀ : ℂ)‖ ≤ s_scale m * (K m) ^ j :=
      (div_le_iff₀ (pow_pos (hK_pos m) j)).mp h1
    rw [inv_mul_le_iff₀ (hs_pos m)]
    linarith
  have hf_jet_eq : ∀ m, ∃ j₀ : Fin b, ‖(Polynomial.derivative^[j₀.val] (f m)).eval (x₀ : ℂ)‖ = (K m) ^ j₀.val := by
    intro m
    refine ⟨j_max m, ?_⟩
    dsimp only [f]
    rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hs_pos m)]
    dsimp only [s_scale]
    have hpos : 0 < ‖(Polynomial.derivative^[(j_max m).val] (f₀ m)).eval (x₀ : ℂ)‖ :=
      norm_pos_iff.mpr (fun h0 => by
        have := hs_pos m; dsimp only [s_scale] at this; rw [h0, norm_zero, zero_div] at this; linarith)
    field_simp [hpos.ne', (pow_pos (hK_pos m) (j_max m).val).ne']
  -- Step 2: Factor zeros in G = ball x₀ R_star and extract holomorphic-log limit h_lim on G!
  obtain ⟨φ₁, q, Z, g, Z_lim, hφ₁_mono, hq_le, hZlim_monic, _, _, hZg, hZ_unif⟩ :=
    poly_factor_zeros_in_ball hR_star hf_ne hf_cnt
  let E : Finset ℂ := Z_lim.roots.toFinset
  have hE_iff : ∀ z : ℂ, z ∈ E ↔ Z_lim.eval z = 0 := fun z => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hZlim_monic.ne_zero]; rfl
  let A_C : Polynomial ℂ := A.map (algebraMap ℝ ℂ)
  have hAC_ne : A_C ≠ 0 := fun h => hAx₀_ne (by simp [A_C, h])
  let E_A : Finset ℂ := E ∪ A_C.roots.toFinset
  -- Construct holomorphic log h m on ball x₀ R_star with Re (h m z) = log ‖g m z‖ / K (φ₁ m),
  -- deriv (h m) z = g_m'(z) / (K (φ₁ m) * g_m(z)), Im (h m x₀) = 0!
  have hex_h : ∀ m, ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (x₀ : ℂ) R_star) ∧
      (∀ z ∈ ball (x₀ : ℂ) R_star, (h z).re = Real.log ‖(g m).eval z‖ / K (φ₁ m)) ∧
      (h (x₀ : ℂ)).im = 0 ∧
      (∀ z ∈ ball (x₀ : ℂ) R_star,
        deriv h z = (g m).derivative.eval z / ((K (φ₁ m) : ℂ) * (g m).eval z)) := by
    intro m
    have hg_anal : AnalyticOnNhd ℂ (fun z => (g m).eval z) (ball (x₀ : ℂ) R_star) :=
      (g m).differentiable.differentiableOn.analyticOnNhd isOpen_ball
    obtain ⟨h₀, hh₀_anal, hh₀_re, hh₀_im, hh₀_deriv⟩ :=
      exists_analyticOnNhd_re_eq_log_norm_of_ball hR_star hg_anal (hZg m).2.2.2.2.2
    have hK0 : (K (φ₁ m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hK_pos (φ₁ m)).ne'
    refine ⟨fun z => h₀ z / (K (φ₁ m) : ℂ),
      fun z hz => (hh₀_anal z hz).div analyticAt_const hK0,
      fun z hz => ?_, ?_, fun z hz => ?_⟩
    · dsimp only
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hh₀_re z hz, div_eq_mul_inv]
    · dsimp only
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hh₀_im, mul_zero, zero_mul, add_zero]
    · have hd0 : HasDerivAt h₀ (deriv h₀ z) z := (hh₀_anal z hz).differentiableAt.hasDerivAt
      have hd1 : HasDerivAt (fun w => h₀ w / (K (φ₁ m) : ℂ)) (deriv h₀ z / (K (φ₁ m) : ℂ)) z :=
        hd0.div_const (K (φ₁ m) : ℂ)
      rw [hd1.deriv, hh₀_deriv z hz, (Polynomial.hasDerivAt (g m) z).deriv, div_div, mul_comm]
  choose h hh_anal hh_re hh_im hh_deriv using hex_h
  -- Uniform local upper bound on Re (h m) via exp_upper_of_annihilator + maximum modulus!
  have hh_ub : ∀ ρ : ℝ, 0 < ρ → ρ < R_star →
      ∃ M_ub : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ z ∈ ball (x₀ : ℂ) ρ, (h m z).re ≤ M_ub := by
    intro ρ hρ hρR
    obtain ⟨ρ₁, hρρ₁, hρ₁R, hρ₁_avoid⟩ := exists_circle_disjoint_finset (x₀ : ℂ) hρR E_A
    have hρ₁_pos : 0 < ρ₁ := hρ.trans hρρ₁
    have hZlim_ne : ∀ z ∈ sphere (x₀ : ℂ) ρ₁, Z_lim.eval z ≠ 0 := fun z hz h0 =>
      hρ₁_avoid z (Finset.mem_union_left _ ((hE_iff z).mpr h0)) (mem_sphere_iff_norm.mp hz)
    have hAsph : ∀ z ∈ sphere (x₀ : ℂ) ρ₁, A_C.eval z ≠ 0 := fun z hz h0 =>
      hρ₁_avoid z (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hAC_ne).mpr h0)))
        (mem_sphere_iff_norm.mp hz)
    obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere (x₀ : ℂ) ρ₁).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hρ₁_pos.le) (Polynomial.continuous Z_lim).norm.continuousOn
    let η : ℝ := ‖Z_lim.eval z_min‖ / 2
    have hη_pos : 0 < η := half_pos (norm_pos_iff.mpr (hZlim_ne z_min hz_min))
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hZ_unif (sphere (x₀ : ℂ) ρ₁) (isCompact_sphere _ _)).1 η hη_pos)
    obtain ⟨C_ρ, hC_ρ0, hexp_bd⟩ := exp_upper_of_annihilator A B₁ M hM hρ₁_pos hAx₀_ne hAsph
    refine ⟨C_ρ + |Real.log (1 / η)|, m₀, fun m hm z hz => ?_⟩
    have hg_sph : ∀ w ∈ sphere (x₀ : ℂ) ρ₁, ‖(g m).eval w‖ ≤ (1 / η) * Real.exp (C_ρ * K (φ₁ m)) := by
      intro w hw
      have hZw : η ≤ ‖(Z m).eval w‖ := by
        have h1 : ‖Z_lim.eval w - (Z m).eval w‖ < η := by simpa [dist_eq_norm] using hm₀ m hm w hw
        have h2 : 2 * η ≤ ‖Z_lim.eval w‖ := by
          have hminw : ‖Z_lim.eval z_min‖ ≤ ‖Z_lim.eval w‖ := hmin hw
          dsimp only [η]; linarith
        linarith [norm_sub_norm_le (Z_lim.eval w) ((Z m).eval w)]
      have hfw : ‖(f (φ₁ m)).eval w‖ ≤ Real.exp (C_ρ * K (φ₁ m)) :=
        hexp_bd (List.ofFn (γ_seq (φ₁ m))) (K (φ₁ m)) (f (φ₁ m)) List.length_ofFn
          (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hγ_seq_mem (φ₁ m) j)
          (hK_ge1 (φ₁ m)) (hL_kills_f (φ₁ m)) (hf_jet_le (φ₁ m)) w (sphere_subset_closedBall hw)
      have hfac := congrArg (Polynomial.eval w) (hZg m).2.2.2.2.1
      conv_rhs at hfac => rw [eval_mul]
      have hmul_eq : ‖(Z m).eval w‖ * ‖(g m).eval w‖ = ‖(f (φ₁ m)).eval w‖ := by
        rw [← norm_mul, ← hfac]
      have hZ_pos : 0 < ‖(Z m).eval w‖ := hη_pos.trans_le hZw
      calc ‖(g m).eval w‖ = ‖(f (φ₁ m)).eval w‖ / ‖(Z m).eval w‖ := by
            rw [← hmul_eq, mul_div_cancel_left₀ _ hZ_pos.ne']
        _ ≤ Real.exp (C_ρ * K (φ₁ m)) / η :=
            div_le_div₀ (Real.exp_pos _).le hfw hη_pos hZw
        _ = (1 / η) * Real.exp (C_ρ * K (φ₁ m)) := by ring
    have hg_z : ‖(g m).eval z‖ ≤ (1 / η) * Real.exp (C_ρ * K (φ₁ m)) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (g m).differentiable.differentiableOn.diffContOnCl
        (fun w hw => hg_sph w (frontier_ball_subset_sphere hw))
        (subset_closure (ball_subset_ball hρρ₁.le hz))
    have hgz_pos : 0 < ‖(g m).eval z‖ := norm_pos_iff.mpr ((hZg m).2.2.2.2.2 z (ball_subset_ball hρR.le hz))
    rw [hh_re m z (ball_subset_ball hρR.le hz)]
    have hlog_le : Real.log ‖(g m).eval z‖ ≤ Real.log (1 / η) + C_ρ * K (φ₁ m) := by
      calc Real.log ‖(g m).eval z‖
          ≤ Real.log ((1 / η) * Real.exp (C_ρ * K (φ₁ m))) := Real.log_le_log hgz_pos hg_z
        _ = Real.log (1 / η) + C_ρ * K (φ₁ m) := by
            rw [Real.log_mul (one_div_pos.mpr hη_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1 : Real.log (1 / η) / K (φ₁ m) ≤ |Real.log (1 / η)| := by
      calc Real.log (1 / η) / K (φ₁ m) ≤ |Real.log (1 / η)| / K (φ₁ m) :=
            div_le_div_of_nonneg_right (le_abs_self _) (hK_pos (φ₁ m)).le
        _ ≤ |Real.log (1 / η)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (hK_ge1 (φ₁ m))
        _ = |Real.log (1 / η)| := div_one _
    calc Real.log ‖(g m).eval z‖ / K (φ₁ m)
        ≤ (Real.log (1 / η) + C_ρ * K (φ₁ m)) / K (φ₁ m) :=
          div_le_div_of_nonneg_right hlog_le (hK_pos (φ₁ m)).le
      _ = Real.log (1 / η) / K (φ₁ m) + C_ρ := by field_simp [(hK_pos (φ₁ m)).ne']
      _ ≤ C_ρ + |Real.log (1 / η)| := by linarith
  -- Apply holomorphic_log_compactness and rule out Re h → -∞ via cauchy_lower_of_jet_norm!
  obtain ⟨φ₂, hφ₂_mono, hcase⟩ := holomorphic_log_compactness hR_star hh_anal hh_im hh_ub
  let φ_tot : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_tot_mono : StrictMono φ_tot := hφ₁_mono.comp hφ₂_mono
  have hK_tot_lim : Tendsto (fun m => K (φ_tot m)) atTop atTop := hK_tendsto.comp hφ_tot_mono.tendsto_atTop
  rcases hcase with hdiv | ⟨h_lim, hhlim_anal, hhlim_conv⟩
  · -- Contradict cauchy_lower_of_jet_norm on closedBall x₀ (R_star / 2)!
    let δ : ℝ := R_star / 2
    have hδ : 0 < δ := half_pos hR_star
    have hsub : closedBall (x₀ : ℂ) δ ⊆ ball (x₀ : ℂ) R_star := closedBall_subset_ball (half_lt_self hR_star)
    let c_low : ℝ := min 1 (δ ^ (b - 1)) / (Nat.factorial (b - 1) : ℝ)
    have hc_low : 0 < c_low := by
      have : 0 < min 1 (δ ^ (b - 1)) := lt_min zero_lt_one (pow_pos hδ _)
      have : (0 : ℝ) < (Nat.factorial (b - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      positivity
    let L : ℝ := |Real.log (c_low / ((2 * R_star) ^ q + 1))| + 1
    have hdiv_ev := hdiv (closedBall (x₀ : ℂ) δ) (isCompact_closedBall _ _) hsub L
    obtain ⟨m, hm⟩ := hdiv_ev.exists
    obtain ⟨z, hz, hfz_ge⟩ := cauchy_lower_of_jet_norm hb_pos (hK_ge1 (φ_tot m)) hδ (hf_jet_eq (φ_tot m))
    have hre_le : (h (φ₂ m) z).re ≤ -L := hm z hz
    have hzB : z ∈ ball (x₀ : ℂ) R_star := hsub hz
    rw [hh_re (φ₂ m) z hzB] at hre_le
    have hlog_le : Real.log ‖(g (φ₂ m)).eval z‖ ≤ -L * K (φ_tot m) := by
      have := (div_le_iff₀ (hK_pos (φ_tot m))).mp hre_le; linarith
    have hgz_pos : 0 < ‖(g (φ₂ m)).eval z‖ := norm_pos_iff.mpr ((hZg (φ₂ m)).2.2.2.2.2 z hzB)
    have hg_le : ‖(g (φ₂ m)).eval z‖ ≤ Real.exp (-L) := by
      have h1 : -L * K (φ_tot m) ≤ -L := by
        have hLpos : 0 < L := by dsimp only [L]; positivity
        nlinarith [hK_ge1 (φ_tot m)]
      calc ‖(g (φ₂ m)).eval z‖ = Real.exp (Real.log ‖(g (φ₂ m)).eval z‖) := (Real.exp_log hgz_pos).symm
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (hlog_le.trans h1)
    have hfac := congrArg (Polynomial.eval z) (hZg (φ₂ m)).2.2.2.2.1
    conv_rhs at hfac => rw [eval_mul]
    have hf_le : ‖(f (φ_tot m)).eval z‖ ≤ (2 * R_star) ^ q * Real.exp (-L) := by
      change ‖(f (φ₁ (φ₂ m))).eval z‖ ≤ _
      rw [hfac, norm_mul]
      exact mul_le_mul ((hZg (φ₂ m)).2.2.2.1 z hzB) hg_le (norm_nonneg _) (by positivity)
    have hexp_lt : Real.exp (-L) < c_low / ((2 * R_star) ^ q + 1) := by
      have hpos_r : 0 < c_low / ((2 * R_star) ^ q + 1) := by positivity
      have h1 : -L < Real.log (c_low / ((2 * R_star) ^ q + 1)) := by
        dsimp only [L]; linarith [neg_abs_le (Real.log (c_low / ((2 * R_star) ^ q + 1)))]
      calc Real.exp (-L) < Real.exp (Real.log (c_low / ((2 * R_star) ^ q + 1))) := Real.exp_lt_exp.mpr h1
        _ = c_low / ((2 * R_star) ^ q + 1) := Real.exp_log hpos_r
    have hf_lt : ‖(f (φ_tot m)).eval z‖ < c_low := by
      have h1 : (2 * R_star) ^ q * Real.exp (-L) < ((2 * R_star) ^ q + 1) * (c_low / ((2 * R_star) ^ q + 1)) := by
        have h2 : (2 * R_star) ^ q * Real.exp (-L) ≤ ((2 * R_star) ^ q + 1) * Real.exp (-L) := by
          nlinarith [Real.exp_pos (-L)]
        have h3 : ((2 * R_star) ^ q + 1) * Real.exp (-L) < ((2 * R_star) ^ q + 1) * (c_low / ((2 * R_star) ^ q + 1)) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
        linarith
      have hden : ((2 * R_star) ^ q + 1 : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ hden] at h1
      linarith
    linarith
  -- Now h (φ₂ m) → h_lim and deriv (h (φ₂ m)) → deriv h_lim locally uniformly on ball x₀ R_star!
  have hlogf_lim : ∀ z ∈ ball (x₀ : ℂ) R_star, z ∉ E →
      Tendsto (fun m => Real.log ‖(f (φ_tot m)).eval z‖ / K (φ_tot m)) atTop (𝓝 (h_lim z).re) := by
    intro z hz hzE
    have hZlim_ne : Z_lim.eval z ≠ 0 := fun h0 => hzE ((hE_iff z).mpr h0)
    have hZ_lim_z : Tendsto (fun m => (Z (φ₂ m)).eval z) atTop (𝓝 (Z_lim.eval z)) :=
      ((hZ_unif {z} isCompact_singleton).1.tendsto_at (Set.mem_singleton z)).comp hφ₂_mono.tendsto_atTop
    have hlogZ_div : Tendsto (fun m => Real.log ‖(Z (φ₂ m)).eval z‖ / K (φ_tot m)) atTop (𝓝 0) :=
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr hZlim_ne)).tendsto.comp hZ_lim_z.norm).div_atTop hK_tot_lim
    have hh_z : Tendsto (fun m => (h (φ₂ m) z).re) atTop (𝓝 (h_lim z).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((hhlim_conv {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)).1.tendsto_at (Set.mem_singleton z))
    have hsum := hlogZ_div.add hh_z
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hZ_lim_z.eventually (isOpen_ne.mem_nhds hZlim_ne)] with m hZm
    have hfac := congrArg (Polynomial.eval z) (hZg (φ₂ m)).2.2.2.2.1
    conv_rhs at hfac => rw [eval_mul]
    have hgm : (g (φ₂ m)).eval z ≠ 0 := (hZg (φ₂ m)).2.2.2.2.2 z hz
    change Real.log ‖(Z (φ₂ m)).eval z‖ / K (φ₁ (φ₂ m)) + (h (φ₂ m) z).re =
      Real.log ‖(f (φ₁ (φ₂ m))).eval z‖ / K (φ₁ (φ₂ m))
    rw [hh_re (φ₂ m) z hz, ← add_div, ← Real.log_mul (norm_ne_zero_iff.mpr hZm) (norm_ne_zero_iff.mpr hgm),
      ← norm_mul, ← hfac]
  -- Step 3: Conjugation symmetry (h_lim (conj z)).re = (h_lim z).re on G via spectral_projector_cauchy_bound!
  have hhlim_symm : ∀ z ∈ ball (x₀ : ℂ) R_star, (h_lim (conj z)).re = (h_lim z).re := by
    let E_sym : Finset ℂ := E ∪ E.image conj
    have hconj_ball : ∀ z ∈ ball (x₀ : ℂ) R_star, conj z ∈ ball (x₀ : ℂ) R_star := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hrew : conj z - (x₀ : ℂ) = conj (z - (x₀ : ℂ)) := by simp [map_sub, Complex.conj_ofReal]
      rw [hrew, Complex.norm_conj]; exact hz
    obtain ⟨c_gap, hc_gap, hgap_all⟩ := bochner_lam_gap hsys
    have hle_off : ∀ z ∈ ball (x₀ : ℂ) R_star, z ∉ E_sym → (h_lim (conj z)).re ≤ (h_lim z).re := by
      intro z hz hzE
      have hznotE : z ∉ E := fun h => hzE (Finset.mem_union_left _ h)
      have hconjnotE : conj z ∉ E := fun h => hzE (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨conj z, h, Complex.conj_conj z⟩))
      have hcont_z : ContinuousAt (fun w : ℂ => (h_lim w).re) z :=
        Complex.continuous_re.continuousAt.comp (hhlim_anal z hz).continuousAt
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_z (η / 4) (by linarith)
      have hdist_R : 0 < R_star - ‖z - (x₀ : ℂ)‖ := sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hz)
      let ε : ℝ := min (δ₁ / 2) ((R_star - ‖z - (x₀ : ℂ)‖) / 2)
      have hεpos : 0 < ε := lt_min (half_pos hδ₁pos) (half_pos hdist_R)
      have hcl_sub : closedBall z ε ⊆ ball (x₀ : ℂ) R_star := fun w hw => by
        rw [mem_ball, dist_eq_norm]
        have hw1 : ‖w - z‖ ≤ ε := mem_closedBall_iff_norm.mp hw
        have hεR : ε ≤ (R_star - ‖z - (x₀ : ℂ)‖) / 2 := min_le_right _ _
        calc ‖w - (x₀ : ℂ)‖ = ‖(w - z) + (z - (x₀ : ℂ))‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - (x₀ : ℂ)‖ := norm_add_le _ _
          _ < R_star := by linarith
      obtain ⟨C_p, hC_p, hproj⟩ := spectral_projector_cauchy_bound A B₁ (isCompact_singleton (x := z)) hεpos M hc_gap
      have hunif_cl := (hhlim_conv (closedBall z ε) (isCompact_closedBall z ε) hcl_sub).1
      have hf_cl_bd : ∀ᶠ (m : ℕ) in atTop, ∀ w ∈ closedBall z ε,
          ‖(f (φ_tot m)).eval w‖ ≤ (2 * R_star) ^ q * Real.exp (((h_lim z).re + η / 2) * K (φ_tot m)) := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cl (η / 4) (by linarith)] with m hm w hw
        have hwB : w ∈ ball (x₀ : ℂ) R_star := hcl_sub hw
        have hre1 : (h_lim w).re ≤ (h_lim z).re + η / 4 := by
          have hw_dist : dist w z < δ₁ := (mem_closedBall.mp hw).trans_lt
            ((min_le_left _ _).trans_lt (half_lt_self hδ₁pos))
          have h := hδ₁ hw_dist
          rw [Real.dist_eq, abs_lt] at h; linarith
        have hre2 : (h (φ₂ m) w).re ≤ (h_lim w).re + η / 4 := by
          have h1 : ‖h_lim w - h (φ₂ m) w‖ < η / 4 := by simpa [dist_eq_norm] using hm w hw
          have h2 := (Complex.abs_re_le_norm _).trans_lt h1
          rw [Complex.sub_re, abs_lt] at h2; linarith
        have hg_re : Real.log ‖(g (φ₂ m)).eval w‖ / K (φ_tot m) ≤ (h_lim z).re + η / 2 := by
          change Real.log ‖(g (φ₂ m)).eval w‖ / K (φ₁ (φ₂ m)) ≤ _
          rw [← hh_re (φ₂ m) w hwB]; linarith
        have hgz_pos : 0 < ‖(g (φ₂ m)).eval w‖ := norm_pos_iff.mpr ((hZg (φ₂ m)).2.2.2.2.2 w hwB)
        have hg_bd : ‖(g (φ₂ m)).eval w‖ ≤ Real.exp (((h_lim z).re + η / 2) * K (φ_tot m)) := by
          have hlog : Real.log ‖(g (φ₂ m)).eval w‖ ≤ ((h_lim z).re + η / 2) * K (φ_tot m) :=
            (div_le_iff₀ (hK_pos (φ_tot m))).mp hg_re
          calc ‖(g (φ₂ m)).eval w‖ = Real.exp (Real.log ‖(g (φ₂ m)).eval w‖) := (Real.exp_log hgz_pos).symm
            _ ≤ Real.exp (((h_lim z).re + η / 2) * K (φ_tot m)) := Real.exp_le_exp.mpr hlog
        have hfac := congrArg (Polynomial.eval w) (hZg (φ₂ m)).2.2.2.2.1
        conv_rhs at hfac => rw [eval_mul]
        change ‖(f (φ₁ (φ₂ m))).eval w‖ ≤ _
        rw [hfac, norm_mul]
        exact mul_le_mul ((hZg (φ₂ m)).2.2.2.1 w hwB) hg_bd (norm_nonneg _) (by positivity)
      have hf_conj_ne : ∀ᶠ (m : ℕ) in atTop, (f (φ_tot m)).eval (conj z) ≠ 0 := by
        have hZlim_conj : Z_lim.eval (conj z) ≠ 0 := fun h0 => hconjnotE ((hE_iff (conj z)).mpr h0)
        have hZ_lim_conj : Tendsto (fun m => (Z (φ₂ m)).eval (conj z)) atTop (𝓝 (Z_lim.eval (conj z))) :=
          ((hZ_unif {conj z} isCompact_singleton).1.tendsto_at (Set.mem_singleton (conj z))).comp
            hφ₂_mono.tendsto_atTop
        filter_upwards [hZ_lim_conj.eventually (isOpen_ne.mem_nhds hZlim_conj)] with m hZm
        have hfac := congrArg (Polynomial.eval (conj z)) (hZg (φ₂ m)).2.2.2.2.1
        conv_rhs at hfac => rw [eval_mul]
        change (f (φ₁ (φ₂ m))).eval (conj z) ≠ 0
        rw [hfac]
        exact mul_ne_zero hZm ((hZg (φ₂ m)).2.2.2.2.2 (conj z) (hconj_ball z hz))
      have hrefl_bd : ∀ᶠ (m : ℕ) in atTop,
          Real.log ‖(f (φ_tot m)).eval (conj z)‖ / K (φ_tot m) ≤
            (h_lim z).re + η / 2 +
            Real.log ((M : ℝ) * C_p * (2 * R_star) ^ q) / K (φ_tot m) +
            Real.log ((1 + (K (φ_tot m)) ^ 2) ^ (M - 1)) / K (φ_tot m) := by
        filter_upwards [hf_cl_bd, hf_conj_ne] with m hbd_m hf0
        let B_f : ℝ := (2 * R_star) ^ q * Real.exp (((h_lim z).re + η / 2) * K (φ_tot m))
        let S_m : Finset ℕ := Finset.univ.image (ν (π (φ_tot m)))
        let a_m : ℕ → ℂ := fun ℓ =>
          if h : ∃ j : Fin M, ν (π (φ_tot m)) j = ℓ then
            ((s_scale (φ_tot m) : ℂ)⁻¹) * a (π (φ_tot m)) (Classical.choose h)
          else 0
        have hf_eq_Sm : f (φ_tot m) = ∑ ℓ ∈ S_m, Polynomial.C (a_m ℓ) * (e ℓ).map (algebraMap ℝ ℂ) := by
          dsimp only [f, f₀, S_m]
          rw [Finset.mul_sum, Finset.sum_image (fun j₁ _ j₂ _ h => (hν_mono (π (φ_tot m))).injective h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hex : ∃ j' : Fin M, ν (π (φ_tot m)) j' = ν (π (φ_tot m)) j := ⟨j, rfl⟩
          have hch : Classical.choose hex = j := (hν_mono (π (φ_tot m))).injective (Classical.choose_spec hex)
          simp only [a_m, dite_eq_left hex, hch, map_mul, mul_assoc]
        have htot : ‖(f (φ_tot m)).eval (conj z)‖ ≤
            ((M : ℝ) * C_p * (2 * R_star) ^ q) * (1 + (K (φ_tot m)) ^ 2) ^ (M - 1) *
              Real.exp (((h_lim z).re + η / 2) * K (φ_tot m)) := by
          rw [hf_eq_Sm]
          change ‖(Polynomial.evalRingHom (conj z)) (∑ ℓ ∈ S_m, _)‖ ≤ _
          rw [map_sum]
          have hcard_Sm : S_m.card ≤ M := Finset.card_image_le.trans_eq (Fintype.card_fin M)
          calc ‖∑ ℓ ∈ S_m, _‖
              ≤ ∑ ℓ ∈ S_m, ‖(Polynomial.C (a_m ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).eval (conj z)‖ := norm_sum_le _ _
            _ = ∑ ℓ ∈ S_m, ‖(Polynomial.C (a_m ℓ) * (e ℓ).map (algebraMap ℝ ℂ)).eval z‖ :=
                Finset.sum_congr rfl fun ℓ _ => norm_C_mul_eval_map_conj _ _ _
            _ ≤ ∑ _ℓ ∈ S_m, C_p * (1 + Λ (φ_tot m)) ^ (M - 1) * B_f := by
                refine Finset.sum_le_sum fun ℓ hℓ => hproj S_m e lam a_m (Λ (φ_tot m))
                  hcard_Sm (by linarith [hΛ_ge1 (φ_tot m)])
                  (fun q _ => bochnerOpC_eigen hsys q)
                  (fun q hq => by
                    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
                    have hle : ν (π (φ_tot m)) j ≤ ν (π (φ_tot m)) ⟨M - 1, by omega⟩ :=
                      (hν_mono (π (φ_tot m))).monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
                    exact ⟨bochner_lam_nonneg hsys _, (bochner_lam_strictMono hsys).monotone hle⟩)
                  (fun q₁ _ q₂ _ hne => hgap_all q₁ q₂ hne)
                  ℓ hℓ z (Set.mem_singleton z) B_f (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
                  (fun w hw => by rw [← hf_eq_Sm]; exact hbd_m w hw)
            _ ≤ (M : ℝ) * (C_p * (1 + (K (φ_tot m)) ^ 2) ^ (M - 1) * B_f) := by
                simp only [Finset.sum_const, nsmul_eq_mul, hK_sq]
                have hc : (S_m.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard_Sm
                exact mul_le_mul_of_nonneg_right hc
                  (mul_nonneg (mul_nonneg hC_p.le (pow_nonneg (by linarith [hΛ_ge1 (φ_tot m)]) _))
                    (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le))
            _ = ((M : ℝ) * C_p * (2 * R_star) ^ q) * (1 + (K (φ_tot m)) ^ 2) ^ (M - 1) *
                  Real.exp (((h_lim z).re + η / 2) * K (φ_tot m)) := by dsimp only [B_f]; ring
        have hC_pos : 0 < (M : ℝ) * C_p * (2 * R_star) ^ q := by
          have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hpoly_pos : 0 < (1 + (K (φ_tot m)) ^ 2) ^ (M - 1) := by positivity
        have hlog := Real.log_le_log (norm_pos_iff.mpr hf0) htot
        rw [Real.log_mul (mul_pos hC_pos hpoly_pos).ne' (Real.exp_pos _).ne',
          Real.log_mul hC_pos.ne' hpoly_pos.ne', Real.log_exp] at hlog
        have hk := hK_pos (φ_tot m)
        calc Real.log ‖(f (φ_tot m)).eval (conj z)‖ / K (φ_tot m)
            ≤ (Real.log ((M : ℝ) * C_p * (2 * R_star) ^ q) +
                Real.log ((1 + (K (φ_tot m)) ^ 2) ^ (M - 1)) +
                ((h_lim z).re + η / 2) * K (φ_tot m)) / K (φ_tot m) :=
              div_le_div_of_nonneg_right hlog hk.le
          _ = (h_lim z).re + η / 2 +
              Real.log ((M : ℝ) * C_p * (2 * R_star) ^ q) / K (φ_tot m) +
              Real.log ((1 + (K (φ_tot m)) ^ 2) ^ (M - 1)) / K (φ_tot m) := by
            field_simp [hk.ne']; ring
      have hrhs_lim : Tendsto (fun m =>
          (h_lim z).re + η / 2 +
          Real.log ((M : ℝ) * C_p * (2 * R_star) ^ q) / K (φ_tot m) +
          Real.log ((1 + (K (φ_tot m)) ^ 2) ^ (M - 1)) / K (φ_tot m))
          atTop (𝓝 ((h_lim z).re + η / 2)) := by
        have h1 : Tendsto (fun m => Real.log ((M : ℝ) * C_p * (2 * R_star) ^ q) / K (φ_tot m)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hK_tot_lim
        have h2 : Tendsto (fun m => Real.log ((1 + (K (φ_tot m)) ^ 2) ^ (M - 1)) / K (φ_tot m)) atTop (𝓝 0) :=
          (tendsto_log_poly_div (M - 1)).comp hK_tot_lim
        simpa using ((tendsto_const_nhds.add h1).add h2)
      have hle_half := le_of_tendsto_of_tendsto (hlogf_lim (conj z) (hconj_ball z hz) hconjnotE) hrhs_lim hrefl_bd
      linarith
    -- Extend equality across finite set E_sym by continuity
    intro z hz
    have hcont_diff : ContinuousAt (fun w : ℂ => (h_lim (conj w)).re - (h_lim w).re) z :=
      (Complex.continuous_re.continuousAt.comp
        ((hhlim_anal (conj z) (hconj_ball z hz)).continuousAt.comp Complex.continuous_conj.continuousAt)).sub
        (Complex.continuous_re.continuousAt.comp (hhlim_anal z hz).continuousAt)
    have hzero_off : ∀ w ∈ ball (x₀ : ℂ) R_star, w ∉ E_sym → (h_lim (conj w)).re - (h_lim w).re = 0 := by
      intro w hw hwE
      have h1 := hle_off w hw hwE
      have hconj_notE : conj w ∉ E_sym := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hE | hEim
        · exact hwE (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conj w, hE, Complex.conj_conj w⟩))
        · obtain ⟨u, huE, huEq⟩ := Finset.mem_image.mp hEim
          have hw_eq : w = u := by have := congrArg conj huEq; simpa using this.symm
          exact hwE (Finset.mem_union_left _ (hw_eq ▸ huE))
      have h2 := hle_off (conj w) (hconj_ball w hw) hconj_notE
      rw [Complex.conj_conj] at h2
      linarith
    by_contra hne
    have hne0 : (h_lim (conj z)).re - (h_lim z).re ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont_diff
      (|(h_lim (conj z)).re - (h_lim z).re| / 2) (half_pos (abs_pos.mpr hne0))
    let δ' : ℝ := min δ (R_star - ‖z - (x₀ : ℂ)‖)
    have hδ'pos : 0 < δ' := lt_min hδpos (sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hz))
    have hball_inf : (ball z δ').Infinite := by
      have hinj : Set.InjOn (fun t : ℝ => z + (t : ℂ)) (Set.Ioo 0 δ') := fun a _ b _ h =>
        Complex.ofReal_injective (add_left_cancel h)
      refine ((Set.Ioo_infinite hδ'pos).image hinj).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    obtain ⟨w, hw_ball, hw_notE⟩ := (hball_inf.sdiff (Finset.finite_toSet E_sym)).nonempty
    have hw_inR : w ∈ ball (x₀ : ℂ) R_star := by
      rw [mem_ball, dist_eq_norm]
      have hw1 : ‖w - z‖ < δ' := by simpa [mem_ball, dist_eq_norm] using hw_ball
      have hδ'R : δ' ≤ R_star - ‖z - (x₀ : ℂ)‖ := min_le_right _ _
      calc ‖w - (x₀ : ℂ)‖ = ‖(w - z) + (z - (x₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - (x₀ : ℂ)‖ := norm_add_le _ _
        _ < R_star := by linarith
    have hdiff_lt := hδ ((mem_ball.mp hw_ball).trans_le (min_le_left _ _))
    rw [hzero_off w hw_inR hw_notE, Real.dist_eq, zero_sub, abs_neg] at hdiff_lt
    linarith [abs_pos.mpr hne0]
  -- Step 4: H := deriv h_lim satisfies R_{m,l} → H^l on U = ball x₀ R_star \ E, and H ≡ 0 on G!
  let U : Set ℂ := ball (x₀ : ℂ) R_star \ (E : Set ℂ)
  have hU_open : IsOpen U := isOpen_ball.sdiff (Finset.finite_toSet E).isClosed
  let H : ℂ → ℂ := deriv h_lim
  have hH_anal : AnalyticOnNhd ℂ H (ball (x₀ : ℂ) R_star) := hhlim_anal.deriv
  have hne_U : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ U →
      ∀ᶠ (m : ℕ) in atTop, ∀ z ∈ Q, (f (φ_tot m)).eval z ≠ 0 := by
    intro Q hQ hQU
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact Eventually.of_forall fun _ _ h => h.elim
    · have hZlim_ne : ∀ z ∈ Q, Z_lim.eval z ≠ 0 := fun z hz h0 => (hQU hz).2 ((hE_iff z).mpr h0)
      obtain ⟨z_min, hz_min, hmin⟩ := hQ.exists_isMinOn hQne (Polynomial.continuous Z_lim).norm.continuousOn
      let η : ℝ := ‖Z_lim.eval z_min‖ / 2
      have hη : 0 < η := half_pos (norm_pos_iff.mpr (hZlim_ne z_min hz_min))
      have hZ_ev := hφ₂_mono.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp (hZ_unif Q hQ).1 η hη)
      filter_upwards [hZ_ev] with m hm z hz
      have hZm_ne : (Z (φ₂ m)).eval z ≠ 0 := by
        have h1 : ‖Z_lim.eval z - (Z (φ₂ m)).eval z‖ < η := by simpa [dist_eq_norm] using hm z hz
        have h2 : 2 * η ≤ ‖Z_lim.eval z‖ := by
          have hminz : ‖Z_lim.eval z_min‖ ≤ ‖Z_lim.eval z‖ := hmin hz
          dsimp only [η]; linarith
        have h3 : η < ‖(Z (φ₂ m)).eval z‖ := by linarith [norm_sub_norm_le (Z_lim.eval z) ((Z (φ₂ m)).eval z)]
        exact norm_pos_iff.mp (hη.trans h3)
      have hfac := congrArg (Polynomial.eval z) (hZg (φ₂ m)).2.2.2.2.1
      conv_rhs at hfac => rw [eval_mul]
      change (f (φ₁ (φ₂ m))).eval z ≠ 0
      rw [hfac]
      exact mul_ne_zero hZm_ne ((hZg (φ₂ m)).2.2.2.2.2 z (hQU hz).1)
  -- First-order ratio convergence: f_m' / (K_m * f_m) = deriv h_m + K_m⁻¹ * (Z_m' / Z_m) → H on compacts of U
  have hR1_lim : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ U →
      TendstoUniformlyOn
        (fun m z => (f (φ_tot m)).derivative.eval z / ((K (φ_tot m) : ℂ) * (f (φ_tot m)).eval z))
        H atTop Q := by
    intro Q hQ hQU
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact tendstoUniformlyOn_empty
    · have hQ_sub_G : Q ⊆ ball (x₀ : ℂ) R_star := fun z hz => (hQU hz).1
      have hdh := (hhlim_conv Q hQ hQ_sub_G).2
      have hZlim_ne : ∀ z ∈ Q, Z_lim.eval z ≠ 0 := fun z hz h0 => (hQU hz).2 ((hE_iff z).mpr h0)
      obtain ⟨z_min, hz_min, hmin⟩ := hQ.exists_isMinOn hQne (Polynomial.continuous Z_lim).norm.continuousOn
      let η : ℝ := ‖Z_lim.eval z_min‖ / 2
      have hη : 0 < η := half_pos (norm_pos_iff.mpr (hZlim_ne z_min hz_min))
      obtain ⟨z_max, _, hmax⟩ := hQ.exists_isMaxOn hQne (Polynomial.continuous Z_lim.derivative).norm.continuousOn
      let M_Z' : ℝ := ‖Z_lim.derivative.eval z_max‖ + 1
      have hZ_ev := hφ₂_mono.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp (hZ_unif Q hQ).1 η hη)
      have hZ'_ev := hφ₂_mono.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp (hZ_unif Q hQ).2 1 zero_lt_one)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hK_ev : ∀ᶠ (m : ℕ) in atTop, (2 * M_Z' / η + 1) / ε < K (φ_tot m) :=
        ((Filter.tendsto_atTop.mp hK_tot_lim) ((2 * M_Z' / η + 1) / ε + 1)).mono fun m hm => by linarith
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdh (ε / 2) (half_pos hε),
        hZ_ev, hZ'_ev, hK_ev] with m hdm hZm hZ'm hKm z hz
      have hZw : η ≤ ‖(Z (φ₂ m)).eval z‖ := by
        have h1 : ‖Z_lim.eval z - (Z (φ₂ m)).eval z‖ < η := by simpa [dist_eq_norm] using hZm z hz
        have h2 : 2 * η ≤ ‖Z_lim.eval z‖ := by
          have hminz : ‖Z_lim.eval z_min‖ ≤ ‖Z_lim.eval z‖ := hmin hz
          dsimp only [η]; linarith
        linarith [norm_sub_norm_le (Z_lim.eval z) ((Z (φ₂ m)).eval z)]
      have hZ'w : ‖(Z (φ₂ m)).derivative.eval z‖ ≤ M_Z' := by
        have h1 : ‖Z_lim.derivative.eval z - (Z (φ₂ m)).derivative.eval z‖ < 1 := by
          simpa [dist_eq_norm] using hZ'm z hz
        have h2 : ‖Z_lim.derivative.eval z‖ ≤ ‖Z_lim.derivative.eval z_max‖ := hmax hz
        have htri := norm_sub_norm_le ((Z (φ₂ m)).derivative.eval z) (Z_lim.derivative.eval z)
        rw [norm_sub_rev] at htri; dsimp only [M_Z']; linarith
      have hZne : (Z (φ₂ m)).eval z ≠ 0 := norm_pos_iff.mp (hη.trans_le hZw)
      have hgne : (g (φ₂ m)).eval z ≠ 0 := (hZg (φ₂ m)).2.2.2.2.2 z (hQ_sub_G hz)
      have hK0 : (K (φ_tot m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hK_pos (φ_tot m)).ne'
      have hsplit : (f (φ_tot m)).derivative.eval z / ((K (φ_tot m) : ℂ) * (f (φ_tot m)).eval z) =
          deriv (h (φ₂ m)) z + (Z (φ₂ m)).derivative.eval z / ((K (φ_tot m) : ℂ) * (Z (φ₂ m)).eval z) := by
        have hfac := (hZg (φ₂ m)).2.2.2.2.1
        have hderiv_fac := congrArg (fun P : Polynomial ℂ => P.derivative.eval z) hfac
        conv_rhs at hderiv_fac => rw [derivative_mul, eval_add, eval_mul, eval_mul]
        have hev_fac := congrArg (Polynomial.eval z) hfac
        conv_rhs at hev_fac => rw [eval_mul]
        change (f (φ₁ (φ₂ m))).derivative.eval z / ((K (φ₁ (φ₂ m)) : ℂ) * (f (φ₁ (φ₂ m))).eval z) =
          deriv (h (φ₂ m)) z + (Z (φ₂ m)).derivative.eval z / ((K (φ₁ (φ₂ m)) : ℂ) * (Z (φ₂ m)).eval z)
        rw [hderiv_fac, hev_fac, hh_deriv (φ₂ m) z (hQ_sub_G hz)]
        field_simp [hK0, hZne, hgne]
        ring
      rw [hsplit, dist_eq_norm]
      have hrew : H z - (deriv (h (φ₂ m)) z + (Z (φ₂ m)).derivative.eval z / ((K (φ_tot m) : ℂ) * (Z (φ₂ m)).eval z)) =
          (H z - deriv (h (φ₂ m)) z) - (Z (φ₂ m)).derivative.eval z / ((K (φ_tot m) : ℂ) * (Z (φ₂ m)).eval z) := by ring
      rw [hrew]
      have h1 : ‖H z - deriv (h (φ₂ m)) z‖ < ε / 2 := by simpa [dist_eq_norm] using hdm z hz
      have h2 : ‖(Z (φ₂ m)).derivative.eval z / ((K (φ_tot m) : ℂ) * (Z (φ₂ m)).eval z)‖ < ε / 2 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hK_pos (φ_tot m))]
        have hM_Z'0 : 0 ≤ M_Z' := by dsimp only [M_Z']; positivity
        calc ‖(Z (φ₂ m)).derivative.eval z‖ / (K (φ_tot m) * ‖(Z (φ₂ m)).eval z‖)
            ≤ M_Z' / (K (φ_tot m) * η) :=
              div_le_div₀ hM_Z'0 hZ'w (mul_pos (hK_pos _) hη)
                (mul_le_mul_of_nonneg_left hZw (hK_pos _).le)
          _ = (M_Z' / η) / K (φ_tot m) := by rw [div_div, mul_comm (K (φ_tot m)) η]
          _ < ε / 2 := by
              rw [div_lt_iff₀ (hK_pos (φ_tot m))]
              have hKm' := (div_lt_iff₀ hε).mp hKm
              linarith [show 2 * M_Z' / η = 2 * (M_Z' / η) by ring]
      exact (norm_sub_le _ _).trans_lt (by linarith)
  have hRl_lim := ratio_powers_tendsto hU_open hK_tot_lim
    (hH_anal.continuousOn.mono Set.sdiff_subset) hne_U hR1_lim
  -- Plug into annihilator_symbol_split on U to deduce ∏ (A_C(z) H(z)^2 + γ₀ j) = 0 on U!
  have hsym_zero : ∀ z ∈ U,
      (List.map (fun g : ℝ => A_C.eval z * H z ^ 2 + (g : ℂ)) (List.ofFn γ₀)).prod = 0 := by
    intro z hz
    rw [← elemSymm_gen_poly]
    obtain ⟨C_rem, hC_rem0, hsplit⟩ := annihilator_symbol_split A B₁ M (isCompact_singleton (x := z))
    have hmain_lim : Tendsto (fun m =>
        ∑ k ∈ Finset.range (M + 1),
          (elemSymm (List.ofFn (γ_seq (φ_tot m))) (M - k) : ℂ) * (A_C.eval z) ^ k *
            ((Polynomial.derivative^[2 * k] (f (φ_tot m))).eval z /
              (((K (φ_tot m) : ℂ) ^ (2 * k)) * (f (φ_tot m)).eval z)))
        atTop (𝓝 (∑ k ∈ Finset.range ((List.ofFn γ₀).length + 1),
          (elemSymm (List.ofFn γ₀) ((List.ofFn γ₀).length - k) : ℂ) * (A_C.eval z * H z ^ 2) ^ k)) := by
      simp only [List.length_ofFn]
      refine finset_sum_tendsto _ fun k _ => ?_
      have h1 : Tendsto (fun m => (elemSymm (List.ofFn (γ_seq (φ_tot m))) (M - k) : ℂ))
          atTop (𝓝 (elemSymm (List.ofFn γ₀) (M - k) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((elemSymm_tendsto hγ_seq_lim (M - k)).comp hφ_tot_mono.tendsto_atTop)
      have h2 := (hRl_lim (2 * k) {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)).tendsto_at
        (Set.mem_singleton z)
      have h3 := (h1.mul (tendsto_const_nhds (x := (A_C.eval z) ^ k))).mul h2
      convert h3 using 1
      congr 1
      rw [mul_pow, ← pow_mul, mul_assoc]
    have hrem_lim : Tendsto (fun m =>
        -(∑ k ∈ Finset.range (M + 1),
          (elemSymm (List.ofFn (γ_seq (φ_tot m))) (M - k) : ℂ) * (A_C.eval z) ^ k *
            ((Polynomial.derivative^[2 * k] (f (φ_tot m))).eval z /
              (((K (φ_tot m) : ℂ) ^ (2 * k)) * (f (φ_tot m)).eval z))))
        atTop (𝓝 0) := by
      -- Bound norm by C_rem / K_m * ∑_{l < 2M} ‖R_{m,l}(z)‖ → 0!
      have hR_bdd : ∀ᶠ (m : ℕ) in atTop,
          ∀ l ∈ Finset.range (2 * M),
            ‖(Polynomial.derivative^[l] (f (φ_tot m))).eval z /
              (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z)‖ ≤ ‖H z ^ l‖ + 1 := by
        rw [Filter.eventually_all_finset]
        intro l _
        have hl := (hRl_lim l {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)).tendsto_at
          (Set.mem_singleton z)
        filter_upwards [hl.eventually (Metric.ball_mem_nhds (H z ^ l) zero_lt_one)] with m hm
        rw [dist_eq_norm] at hm
        have htri := norm_sub_norm_le
          ((Polynomial.derivative^[l] (f (φ_tot m))).eval z / (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))
          (H z ^ l)
        linarith
      let B_R : ℝ := C_rem * ∑ l ∈ Finset.range (2 * M), (‖H z ^ l‖ + 1)
      have hbound_0 : Tendsto (fun m => B_R / K (φ_tot m)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hK_tot_lim
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hbound_0) ε hε
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hne_U {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz))
      obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hR_bdd
      refine ⟨max N₁ (max N₂ N₃), fun m hm => ?_⟩
      have hm1 : N₁ ≤ m := le_of_max_le_left hm
      have hm2 : N₂ ≤ m := le_of_max_le_left (le_of_max_le_right hm)
      have hm3 : N₃ ≤ m := le_of_max_le_right (le_of_max_le_right hm)
      have hfz_ne : (f (φ_tot m)).eval z ≠ 0 := hN₂ m hm2 z (Set.mem_singleton z)
      obtain ⟨R_rem, hRbd, hReq⟩ := hsplit (List.ofFn (γ_seq (φ_tot m))) (K (φ_tot m)) List.length_ofFn
        (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hγ_seq_mem (φ_tot m) j) (hK_ge1 (φ_tot m))
      have hev0 := congrArg (Polynomial.eval z) (hReq (f (φ_tot m)))
      rw [hL_kills_f (φ_tot m), eval_zero, eval_add, eval_mul, eval_C] at hev0
      change (0 : ℂ) = (Polynomial.evalRingHom z) (∑ k ∈ Finset.range (M + 1), _) +
        ((K (φ_tot m) : ℂ)⁻¹) * (Polynomial.evalRingHom z) (∑ l ∈ Finset.range (2 * M), _) at hev0
      rw [map_sum, map_sum] at hev0
      have hdiv_eq :
          -(∑ k ∈ Finset.range (M + 1),
            (elemSymm (List.ofFn (γ_seq (φ_tot m))) (M - k) : ℂ) * (A_C.eval z) ^ k *
              ((Polynomial.derivative^[2 * k] (f (φ_tot m))).eval z /
                (((K (φ_tot m) : ℂ) ^ (2 * k)) * (f (φ_tot m)).eval z))) =
          ((K (φ_tot m) : ℂ)⁻¹) * ∑ l ∈ Finset.range (2 * M),
            (R_rem l).eval z *
              ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z)) := by
        have h1 : (∑ k ∈ Finset.range (M + 1),
            (Polynomial.evalRingHom z) (Polynomial.C ((elemSymm (List.ofFn (γ_seq (φ_tot m))) (M - k) : ℂ) *
              ((K (φ_tot m) : ℂ) ^ (2 * k))⁻¹) * A_C ^ k * Polynomial.derivative^[2 * k] (f (φ_tot m)))) /
            (f (φ_tot m)).eval z =
            ∑ k ∈ Finset.range (M + 1),
              (elemSymm (List.ofFn (γ_seq (φ_tot m))) (M - k) : ℂ) * (A_C.eval z) ^ k *
                ((Polynomial.derivative^[2 * k] (f (φ_tot m))).eval z /
                  (((K (φ_tot m) : ℂ) ^ (2 * k)) * (f (φ_tot m)).eval z)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (Polynomial.C _ * A_C ^ k * Polynomial.derivative^[2 * k] (f (φ_tot m))).eval z / _ = _
          simp only [eval_mul, eval_C, eval_pow, div_eq_mul_inv, mul_inv]; ring
        have h2 : (∑ l ∈ Finset.range (2 * M),
            (Polynomial.evalRingHom z) (R_rem l * Polynomial.C (((K (φ_tot m) : ℂ) ^ l)⁻¹) *
              Polynomial.derivative^[l] (f (φ_tot m)))) / (f (φ_tot m)).eval z =
            ∑ l ∈ Finset.range (2 * M),
              (R_rem l).eval z *
                ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                  (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          change (R_rem l * Polynomial.C _ * Polynomial.derivative^[l] (f (φ_tot m))).eval z / _ = _
          simp only [eval_mul, eval_C, div_eq_mul_inv, mul_inv]; ring
        have hdiv0 := congrArg (fun w : ℂ => w / (f (φ_tot m)).eval z) hev0
        rw [zero_div, add_div, mul_div_assoc, h1, h2] at hdiv0
        linear_combination hdiv0
      rw [dist_zero_right, hdiv_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hK_pos (φ_tot m))]
      have hnorm_sum : ‖∑ l ∈ Finset.range (2 * M),
          (R_rem l).eval z *
            ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
              (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))‖ ≤ B_R := by
        calc _ ≤ ∑ l ∈ Finset.range (2 * M),
                ‖(R_rem l).eval z *
                  ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                    (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.range (2 * M), C_rem * (‖H z ^ l‖ + 1) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [norm_mul]
              exact mul_le_mul (hRbd l (Finset.mem_range.mp hl) z (Set.mem_singleton z))
                (hN₃ m hm3 l hl) (norm_nonneg _) hC_rem0
          _ = B_R := (Finset.mul_sum _ _ _).symm
      have hle_BR := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (hK_pos (φ_tot m)).le)
      have hlt_ε := hN₁ m hm1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hC_rem0
        (Finset.sum_nonneg fun _ _ => by positivity)) (hK_pos (φ_tot m)).le), div_eq_inv_mul] at hlt_ε
      dsimp only [B_R] at hle_BR
      linarith
    have h0 := tendsto_nhds_unique hmain_lim.neg hrem_lim
    exact neg_eq_zero.mp h0
  -- Deduce H ≡ 0 on a real subinterval around x₀, hence H ≡ 0 on ALL of ball x₀ R_star!
  have hH_zero : ∀ z ∈ ball (x₀ : ℂ) R_star, H z = 0 := by
    let δ_int : ℝ := min (min (x₀ - a_int) (b_int - x₀)) R_star
    have hδ_int : 0 < δ_int := lt_min (lt_min (sub_pos.mpr hx₀_int.1) (sub_pos.mpr hx₀_int.2)) hR_star
    have hH_real_off : ∀ t : ℝ, |t - x₀| < δ_int → (t : ℂ) ∉ E → H (t : ℂ) = 0 := by
      intro t ht htE
      have ht_R : |t - x₀| < R_star := ht.trans_le (min_le_right _ _)
      have ht_B : (t : ℂ) ∈ ball (x₀ : ℂ) R_star := by
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact ht_R
      have ht_int : a_int < t ∧ t < b_int := by
        have h1 : |t - x₀| < x₀ - a_int := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h2 : |t - x₀| < b_int - x₀ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        rw [abs_lt] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hAt_pos : 0 < A.eval t := hA_pos_int t ht_int.1 ht_int.2
      have hHim : (H (t : ℂ)).im = 0 := im_deriv_eq_zero_of_re_conj_symm hR_star hhlim_anal hhlim_symm ht_R
      have hHreal : H (t : ℂ) = ((H (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hHim])
      have hprod0 := hsym_zero (t : ℂ) ⟨ht_B, htE⟩
      rw [List.prod_eq_zero_iff, List.mem_map] at hprod0
      obtain ⟨g_val, hg_mem, hfac0⟩ := hprod0
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg_mem
      have hγ_nonneg : 0 ≤ γ₀ j := (hγ₀_mem j trivial).1
      have hAt_C : A_C.eval (t : ℂ) = ((A.eval t : ℝ) : ℂ) := by
        dsimp only [A_C]
        rw [Polynomial.eval_map]
        simpa [Polynomial.eval₂_id] using (Polynomial.hom_eval₂ A (RingHom.id ℝ) (algebraMap ℝ ℂ) t).symm
      rw [hAt_C, hHreal] at hfac0
      have hreal0 : A.eval t * (H (t : ℂ)).re ^ 2 + γ₀ j = 0 := by
        have h := congrArg Complex.re hfac0
        simpa [sq] using h
      have hHre0 : (H (t : ℂ)).re = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((H (t : ℂ)).re)])
      exact Complex.ext hHre0 hHim
    have hfreq : ∃ᶠ (z : ℂ) in 𝓝[≠] (x₀ : ℂ), H z = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hWopen, hxW, hWV⟩ := hV
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hWopen (x₀ : ℂ) hxW
      let δ₀ : ℝ := min ε δ_int
      have hδ₀ : 0 < δ₀ := lt_min hεpos hδ_int
      have hinf : (Set.Ioo x₀ (x₀ + δ₀)).Infinite := Set.Ioo_infinite (by linarith)
      let bad_R : Set ℝ := (E.image Complex.re : Set ℝ)
      obtain ⟨t, ht_Ioo, ht_notbad⟩ := (hinf.sdiff (Finset.finite_toSet _)).nonempty
      have ht_notE : (t : ℂ) ∉ E := fun hmem =>
        ht_notbad (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t : ℂ), hmem, Complex.ofReal_re t⟩))
      have ht_lt_δ : |t - x₀| < δ_int := by
        rw [abs_of_pos (sub_pos.mpr ht_Ioo.1)]
        have : δ₀ ≤ δ_int := min_le_right _ _
        linarith [ht_Ioo.2]
      refine ⟨(t : ℂ), hWV ⟨hεsub ?_, ?_⟩, hH_real_off t ht_lt_δ ht_notE⟩
      · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr ht_Ioo.1)]
        have : δ₀ ≤ ε := min_le_left _ _
        linarith [ht_Ioo.2]
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hEq; have := Complex.ofReal_injective hEq; linarith [ht_Ioo.1]
    have hEq0 := hH_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (x₀ : ℂ) R_star).isPreconnected (mem_ball_self hR_star) hfreq
    intro z hz; exact hEq0 hz
  -- Step 5: Rouché contradiction on a circle sphere x₀ ρ_* ⊆ G \ E enclosing closedBall 0 ρ₀!
  have hrad_lt : |x₀| + ρ₀ < R_star := by dsimp only [R_star]; linarith
  obtain ⟨ρ_star, hρ_gt, hρ_lt, hρ_avoid⟩ := exists_circle_disjoint_finset (x₀ : ℂ) hrad_lt E
  have hρ_pos : 0 < ρ_star := by linarith [abs_nonneg x₀]
  let Γ : Set ℂ := sphere (x₀ : ℂ) ρ_star
  have hΓ_comp : IsCompact Γ := isCompact_sphere _ _
  have hΓ_sub_U : Γ ⊆ U := fun z hz =>
    ⟨sphere_subset_ball hρ_lt hz, fun hmem => hρ_avoid z hmem (mem_sphere_iff_norm.mp hz)⟩
  -- Show (S_m f_m)(z) / f_m(z) - 1 → 0 uniformly on Γ!
  have hS_ratio_zero : ∀ᶠ (m : ℕ) in atTop,
      ∀ z ∈ Γ, ‖(applyPolyOp A B₁ (S_ops (φ_tot m)) (f (φ_tot m))).eval z - (f (φ_tot m)).eval z‖ <
        ‖(f (φ_tot m)).eval z‖ := by
    -- Express S_ops (φ_tot m) = List.map (fun b => (1, b * K_m⁻²)) β_m where β_m = (Λ_m / lam_i)_{i ∈ J}
    let β_list : ℕ → List ℂ := fun m =>
      List.map (fun i : Fin M => ((Λ (φ_tot m) / lam (ν (π (φ_tot m)) i) : ℝ) : ℂ)) J.toList
    have hS_rew : ∀ m, S_ops (φ_tot m) =
        List.map (fun b : ℂ => ((1 : ℂ), b * ((K (φ_tot m) : ℂ) ^ 2)⁻¹)) (β_list m) := by
      intro m
      dsimp only [S_ops, β_list]
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      congr 1
      have hK2 : (K (φ_tot m) : ℂ) ^ 2 = (Λ (φ_tot m) : ℂ) := by exact_mod_cast hK_sq (φ_tot m)
      have hΛ0 : (Λ (φ_tot m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hΛ_ge1 (φ_tot m)])
      rw [hK2, Complex.ofReal_div]
      field_simp [hΛ0]
    -- Uniform upper bound on ∏_{b ∈ β_list m} (1 + ‖b‖) for large m (since Λ_m / lam_i → (γ₀ i)⁻¹!)
    have hβ_lim : ∀ i ∈ J, Tendsto (fun m => Λ (φ_tot m) / lam (ν (π (φ_tot m)) i))
        atTop (𝓝 ((γ₀ i)⁻¹)) := by
      intro i hi
      have hγi : 0 < γ₀ i := (Finset.mem_filter.mp hi).2
      have h1 := ((hγ_seq_lim i).comp hφ_tot_mono.tendsto_atTop).inv₀ hγi.ne'
      refine h1.congr fun m => ?_
      dsimp only [Function.comp_apply, γ_seq]
      rw [inv_div]
    let B_β : ℝ := ∏ i ∈ J, (1 + (γ₀ i)⁻¹ + 1)
    have hB_β_pos : 0 < B_β := Finset.prod_pos fun i hi => by
      have hγi : 0 < γ₀ i := (Finset.mem_filter.mp hi).2
      positivity
    have hβ_prod_ev : ∀ᶠ (m : ℕ) in atTop,
        (List.map (fun b : ℂ => 1 + ‖b‖) (β_list m)).prod ≤ B_β := by
      have hall : ∀ᶠ (m : ℕ) in atTop, ∀ i ∈ J,
          Λ (φ_tot m) / lam (ν (π (φ_tot m)) i) ≤ (γ₀ i)⁻¹ + 1 := by
        rw [Filter.eventually_all_finset]
        intro i hi
        filter_upwards [(hβ_lim i hi).eventually (Metric.ball_mem_nhds ((γ₀ i)⁻¹) zero_lt_one)] with m hm
        rw [Real.dist_eq, abs_lt] at hm; linarith
      filter_upwards [hall] with m hm
      dsimp only [β_list, B_β]
      rw [List.map_map, list_map_toList_prod]
      gcongr with i hi
      · intro i _
        dsimp only [Function.comp_apply]
        linarith [norm_nonneg ((Λ (φ_tot m) / lam (ν (π (φ_tot m)) i) : ℝ) : ℂ)]
      · have hpos : 0 ≤ Λ (φ_tot m) / lam (ν (π (φ_tot m)) i) :=
          div_nonneg (by linarith [hΛ_ge1 (φ_tot m)]) (hJ_pos_π i hi (φ_tot m)).le
        simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        linarith [hm i hi]
    -- For each k ∈ Icc 1 J.card, choose Q_k l from iter_bochnerOpC_no_const and bound on Γ
    have hno_const : ∀ k : ℕ, 1 ≤ k → ∃ Q_k : ℕ → Polynomial ℂ, ∀ p : Polynomial ℂ,
        (bochnerOpC A B₁)^[k] p = ∑ l ∈ Finset.Icc 1 (2 * k), Q_k l * (Polynomial.derivative^[l] p) :=
      fun k hk => iter_bochnerOpC_no_const A B₁ k hk
    choose Q_k hQk_eq using hno_const
    have hQk_bd : ∀ k : ℕ, ∀ hk : 1 ≤ k, ∀ l : ℕ, ∃ Mkl : ℝ, 0 ≤ Mkl ∧ ∀ z ∈ Γ, ‖(Q_k k hk l).eval z‖ ≤ Mkl := by
      intro k hk l
      obtain ⟨M0, hM0, hM⟩ := poly_iter_deriv_bound hΓ_comp (Q_k k hk l) 0
      exact ⟨M0, hM0, fun z hz => by simpa using hM 0 le_rfl z hz⟩
    choose Mkl hMkl0 hMkl using hQk_bd
    let C_Q : ℝ := 1 + ∑ k ∈ Finset.Icc 1 J.card, ∑ l ∈ Finset.Icc 1 (2 * k),
      if hk : 1 ≤ k then Mkl k hk l else 0
    have hCQ_pos : 0 < C_Q := by
      dsimp only [C_Q]
      have : 0 ≤ ∑ k ∈ Finset.Icc 1 J.card, ∑ l ∈ Finset.Icc 1 (2 * k),
          if hk : 1 ≤ k then Mkl k hk l else 0 :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by
          split_ifs with hk; exact hMkl0 k hk l; exact le_rfl
      linarith
    -- Since H ≡ 0 on G, R_{m,l} → 0 uniformly on Γ for EVERY 1 ≤ l ≤ 2 * J.card!
    let ε_R : ℝ := 1 / (2 * B_β * C_Q)
    have hε_R : 0 < ε_R := by positivity
    have hR_small : ∀ᶠ (m : ℕ) in atTop,
        ∀ l ∈ Finset.Icc 1 (2 * J.card), ∀ z ∈ Γ,
          ‖(Polynomial.derivative^[l] (f (φ_tot m))).eval z /
            (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z)‖ < ε_R := by
      rw [Filter.eventually_all_finset]
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlim_l := hRl_lim l Γ hΓ_comp hΓ_sub_U
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim_l ε_R hε_R] with m hm z hz
      have hHz : H z = 0 := hH_zero z (hΓ_sub_U hz).1
      have hpow0 : H z ^ l = 0 := by rw [hHz, zero_pow (by omega)]
      have h1 := hm z hz
      rw [hpow0, dist_eq_norm, zero_sub, norm_neg] at h1
      exact h1
    filter_upwards [hne_U Γ hΓ_comp hΓ_sub_U, hβ_prod_ev, hR_small] with m hne_m hβ_m hR_m z hz
    have hfz_ne : (f (φ_tot m)).eval z ≠ 0 := hne_m z hz
    have hfz_pos : 0 < ‖(f (φ_tot m)).eval z‖ := norm_pos_iff.mpr hfz_ne
    obtain ⟨α_m, hα_m_bd, hα_m_eq⟩ := applyPolyOp_one_mul_bochner A B₁ (β_list m) (((K (φ_tot m) : ℂ) ^ 2)⁻¹)
    have hlen_β : (β_list m).length = J.card := by simp [β_list]
    have hS_diff : (applyPolyOp A B₁ (S_ops (φ_tot m)) (f (φ_tot m))).eval z - (f (φ_tot m)).eval z =
        (∑ k ∈ Finset.Icc 1 J.card,
          α_m k * ∑ l ∈ Finset.Icc 1 (2 * k),
            (if hk : 1 ≤ k then (Q_k k hk l).eval z else 0) *
              (((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹) *
              ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))) * (f (φ_tot m)).eval z := by
      rw [hS_rew m, hα_m_eq (f (φ_tot m)), hlen_β, eval_add, add_sub_cancel_left]
      change (Polynomial.evalRingHom z) (∑ k ∈ Finset.Icc 1 J.card, _) = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      change (Polynomial.C (α_m k * (((K (φ_tot m) : ℂ) ^ 2)⁻¹) ^ k) * (bochnerOpC A B₁)^[k] (f (φ_tot m))).eval z = _
      rw [hQk_eq k hk1 (f (φ_tot m)), eval_mul, eval_C]
      change _ * (Polynomial.evalRingHom z) (∑ l ∈ Finset.Icc 1 (2 * k), _) = _
      rw [map_sum, mul_assoc]
      conv_rhs => rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hle2k : l ≤ 2 * k := (Finset.mem_Icc.mp hl).2
      have hK0 : (K (φ_tot m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hK_pos (φ_tot m)).ne'
      simp only [dite_eq_left hk1]
      change (((K (φ_tot m) : ℂ) ^ 2)⁻¹) ^ k * (Q_k k hk1 l * Polynomial.derivative^[l] (f (φ_tot m))).eval z = _
      rw [eval_mul, inv_pow, ← pow_mul]
      have hpow : (((K (φ_tot m) : ℂ) ^ (2 * k))⁻¹) =
          (((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹) * (((K (φ_tot m) : ℂ) ^ l)⁻¹) := by
        rw [← mul_inv, ← pow_add, Nat.sub_add_cancel hle2k]
      rw [hpow]
      field_simp [hK0, hfz_ne]
    rw [hS_diff, norm_mul]
    have hfac_lt1 : ‖∑ k ∈ Finset.Icc 1 J.card,
        α_m k * ∑ l ∈ Finset.Icc 1 (2 * k),
          (if hk : 1 ≤ k then (Q_k k hk l).eval z else 0) *
            (((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹) *
            ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
              (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))‖ < 1 := by
      have hsum_le : ‖∑ k ∈ Finset.Icc 1 J.card,
          α_m k * ∑ l ∈ Finset.Icc 1 (2 * k),
            (if hk : 1 ≤ k then (Q_k k hk l).eval z else 0) *
              (((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹) *
              ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))‖ ≤ B_β * C_Q * ε_R := by
        calc _ ≤ ∑ k ∈ Finset.Icc 1 J.card,
                ‖α_m k * ∑ l ∈ Finset.Icc 1 (2 * k),
                  (if hk : 1 ≤ k then (Q_k k hk l).eval z else 0) *
                    (((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹) *
                    ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                      (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 J.card,
                B_β * ((∑ l ∈ Finset.Icc 1 (2 * k), if hk : 1 ≤ k then Mkl k hk l else 0) * ε_R) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkJ : k ≤ J.card := (Finset.mem_Icc.mp hk).2
              rw [norm_mul]
              have hα1 : ‖α_m k‖ ≤ B_β := (hα_m_bd k).trans hβ_m
              have hinner : ‖∑ l ∈ Finset.Icc 1 (2 * k),
                  (if hk : 1 ≤ k then (Q_k k hk l).eval z else 0) *
                    (((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹) *
                    ((Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                      (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z))‖ ≤
                  (∑ l ∈ Finset.Icc 1 (2 * k), if hk' : 1 ≤ k then Mkl k hk' l else 0) * ε_R := by
                rw [Finset.sum_mul]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
                have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
                have hl2k : l ≤ 2 * k := (Finset.mem_Icc.mp hl).2
                have hl2J : l ∈ Finset.Icc 1 (2 * J.card) := Finset.mem_Icc.mpr ⟨hl1, by omega⟩
                simp only [dite_eq_left hk1, norm_mul]
                have h1 : ‖(Q_k k hk1 l).eval z‖ ≤ Mkl k hk1 l := hMkl k hk1 l z hz
                have h2 : ‖(((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹)‖ ≤ 1 := by
                  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hK_pos _)]
                  exact inv_le_one_of_one_le₀ (one_le_pow₀ (hK_ge1 _))
                have h3 : ‖(Polynomial.derivative^[l] (f (φ_tot m))).eval z /
                    (((K (φ_tot m) : ℂ) ^ l) * (f (φ_tot m)).eval z)‖ ≤ ε_R := (hR_m l hl2J z hz).le
                have h12 : ‖(Q_k k hk1 l).eval z‖ * ‖(((K (φ_tot m) : ℂ) ^ (2 * k - l))⁻¹)‖ ≤ Mkl k hk1 l := by
                  calc _ ≤ Mkl k hk1 l * 1 := mul_le_mul h1 h2 (norm_nonneg _) (hMkl0 k hk1 l)
                    _ = Mkl k hk1 l := mul_one _
                exact mul_le_mul h12 h3 (norm_nonneg _) (hMkl0 k hk1 l)
              exact mul_le_mul hα1 hinner (norm_nonneg _) hB_β_pos.le
          _ = B_β * ((∑ k ∈ Finset.Icc 1 J.card, ∑ l ∈ Finset.Icc 1 (2 * k),
                if hk : 1 ≤ k then Mkl k hk l else 0) * ε_R) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ B_β * (C_Q * ε_R) := by
              gcongr; dsimp only [C_Q]; linarith
          _ = B_β * C_Q * ε_R := by ring
      have hhalf : B_β * C_Q * ε_R = 1 / 2 := by
        dsimp only [ε_R]; field_simp [hB_β_pos.ne', hCQ_pos.ne']
      linarith
    nlinarith
  -- Apply Rouché at one large m to get r ≤ rootCountInBall ≤ r - 1, contradiction!
  obtain ⟨m, hm⟩ := hS_ratio_zero.exists
  have hrouche := polynomial_rouche hρ_pos hm
  have hS_scale : applyPolyOp A B₁ (S_ops (φ_tot m)) (f (φ_tot m)) =
      Polynomial.C ((s_scale (φ_tot m) : ℂ)⁻¹) * applyPolyOp A B₁ (S_ops (φ_tot m)) (f₀ (φ_tot m)) := by
    dsimp only [f]; exact applyPolyOp_C_mul A B₁ _ _ _
  have hge_r : r ≤ rootCountInBall (applyPolyOp A B₁ (S_ops (φ_tot m)) (f (φ_tot m))) (x₀ : ℂ) ρ_star := by
    rw [hS_scale, rootCountInBall_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hs_pos (φ_tot m)).ne'))]
    refine (hS_cnt_ge (φ_tot m)).trans ?_
    unfold rootCountInBall
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro z
    simp only [Multiset.count_filter]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rw [sub_zero] at h1
      calc ‖z - (x₀ : ℂ)‖ ≤ ‖z‖ + ‖(x₀ : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + |x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ < ρ_star := by linarith
    · exact Nat.zero_le _
    · exact le_rfl
  have hle_rm1 : rootCountInBall (f (φ_tot m)) (x₀ : ℂ) ρ_star ≤ r - 1 :=
    (rootCountInBall_mono hρ_lt.le).trans (hf_cnt (φ_tot m))
  omega

/-! ### 5. Theorem 1.1: Unified bounded-disk theorem for Bochner systems -/

/-- **Theorem 1.1 (Unified bounded-disk theorem for Bochner systems).** -/
theorem thm_1_1_bochner_disk_proved
    {e : ℕ → Polynomial ℝ} {A B₁ : Polynomial ℝ} {lam : ℕ → ℝ}
    (hsys : IsBochnerSystem e A B₁ lam)
    (D : ℕ) (_hD : 1 ≤ D) (B : ℝ) (hB : 0 ≤ B) (s : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (p : Polynomial ℂ) (r : ℕ),
        p.Monic → p.natDegree = r → 1 ≤ r → r ≤ D →
        (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) →
        ∀ (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
          t ≤ s → StrictMono n → (∀ a : Fin t, r < n a) →
          r ≤ rootCountInBall
            (p + ∑ a : Fin t, Polynomial.C (c a) * (e (n a)).map (algebraMap ℝ ℂ)) 0 R := by
  classical
  by_contra hcontra
  push Not at hcontra
  -- Extract counterexample sequence with radius m + 1
  have hseq : ∀ m : ℕ, ∃ (p : Polynomial ℂ) (r : ℕ) (t : ℕ) (n : Fin t → ℕ) (c : Fin t → ℂ),
      p.Monic ∧ p.natDegree = r ∧ 1 ≤ r ∧ r ≤ D ∧
      (∀ z : ℂ, p.eval z = 0 → ‖z‖ ≤ B) ∧
      t ≤ s ∧ StrictMono n ∧ (∀ a : Fin t, r < n a) ∧
      rootCountInBall (p + ∑ a : Fin t, Polynomial.C (c a) * (e (n a)).map (algebraMap ℝ ℂ))
        0 ((m : ℝ) + 1) ≤ r - 1 := by
    intro m
    obtain ⟨p, r, hpm, hpd, hr1, hrD, hroots, t, n, c, hts, hn_mono, hn_gt, hlt⟩ :=
      hcontra ((m : ℝ) + 1) (by positivity)
    exact ⟨p, r, t, n, c, hpm, hpd, hr1, hrD, hroots, hts, hn_mono, hn_gt, by omega⟩
  choose p r_seq t n c hpm hpd hr1 hrD hroots hts hn_mono hn_gt hcnt_bad using hseq
  -- Pigeonhole to fix degree r ∈ {1, ..., D}
  obtain ⟨r_fin, hr_inf⟩ := Finite.exists_infinite_fiber
    (fun m : ℕ => (⟨r_seq m, Nat.lt_succ_of_le (hrD m)⟩ : Fin (D + 1)))
  let r : ℕ := r_fin.val
  have hr_step : ∀ N : ℕ, ∃ m > N, r_seq m = r := fun N => by
    obtain ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hr_inf).exists_gt N
    exact ⟨m, hgt, congrArg Fin.val hm⟩
  choose next_r hnext_r_gt hnext_r_eq using hr_step
  let ψ₀ : ℕ → ℕ := Nat.rec (next_r 0) (fun _ prev => next_r prev)
  have hψ₀_mono : StrictMono ψ₀ := strictMono_nat_of_lt_succ fun k => hnext_r_gt (ψ₀ k)
  have hψ₀_r : ∀ m, r_seq (ψ₀ m) = r := fun m => match m with | 0 => hnext_r_eq 0 | m + 1 => hnext_r_eq (ψ₀ m)
  have hr_ge1 : 1 ≤ r := hψ₀_r 0 ▸ hr1 (ψ₀ 0)
  have hr_leD : r ≤ D := hψ₀_r 0 ▸ hrD (ψ₀ 0)
  -- Uniform Bochner expansion of p (ψ₀ m)
  obtain ⟨C_B, hCB0, hexp⟩ := exists_bochner_expansion_bound hsys D hB
  have hexp_m : ∀ m, ∃ a_p : ℕ → ℂ,
      p (ψ₀ m) = ∑ ℓ ∈ Finset.range (r + 1), Polynomial.C (a_p ℓ) * (e ℓ).map (algebraMap ℝ ℂ) ∧
      a_p r = ((e r).leadingCoeff : ℂ)⁻¹ ∧
      ∀ ℓ ≤ r, ‖a_p ℓ‖ ≤ C_B := fun m =>
    hexp (p (ψ₀ m)) r (hpm (ψ₀ m)) ((hpd (ψ₀ m)).trans (hψ₀_r m)) hr_leD (hroots (ψ₀ m))
  choose a_p hap_eq hap_r hap_bd using hexp_m
  -- Combine low expansion and high perturbation into active support S₀ m with a₀ m ℓ ≠ 0
  let a_orig : ℕ → ℕ → ℂ := fun m ℓ =>
    if ℓ ≤ r then a_p m ℓ
    else if h : ∃ idx : Fin (t (ψ₀ m)), n (ψ₀ m) idx = ℓ then c (ψ₀ m) (Classical.choose h) else 0
  let S₀_all : ℕ → Finset ℕ := fun m =>
    Finset.range (r + 1) ∪ (Finset.univ : Finset (Fin (t (ψ₀ m)))).image (n (ψ₀ m))
  let S₀ : ℕ → Finset ℕ := fun m => (S₀_all m).filter (fun ℓ => a_orig m ℓ ≠ 0)
  have hF_eq : ∀ m, p (ψ₀ m) +
      ∑ idx : Fin (t (ψ₀ m)), Polynomial.C (c (ψ₀ m) idx) * (e (n (ψ₀ m) idx)).map (algebraMap ℝ ℂ) =
      ∑ ℓ ∈ S₀ m, Polynomial.C (a_orig m ℓ) * (e ℓ).map (algebraMap ℝ ℂ) := by
    intro m
    have hdisj : Disjoint (Finset.range (r + 1))
        ((Finset.univ : Finset (Fin (t (ψ₀ m)))).image (n (ψ₀ m))) := by
      rw [Finset.disjoint_left]
      intro ℓ hlo hhi
      have h1 : ℓ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlo)
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hhi
      have h2 : r < n (ψ₀ m) idx := hψ₀_r m ▸ hn_gt (ψ₀ m) idx
      omega
    have hall_eq : ∑ ℓ ∈ S₀_all m, Polynomial.C (a_orig m ℓ) * (e ℓ).map (algebraMap ℝ ℂ) =
        p (ψ₀ m) + ∑ idx : Fin (t (ψ₀ m)),
          Polynomial.C (c (ψ₀ m) idx) * (e (n (ψ₀ m) idx)).map (algebraMap ℝ ℂ) := by
      dsimp only [S₀_all]
      rw [Finset.sum_union hdisj]
      congr 1
      · rw [hap_eq m]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have h1 : ℓ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        simp [a_orig, h1]
      · rw [Finset.sum_image (fun i _ j _ h => (hn_mono (ψ₀ m)).injective h)]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hgt : ¬ n (ψ₀ m) idx ≤ r := by have := hψ₀_r m ▸ hn_gt (ψ₀ m) idx; omega
        have hex : ∃ idx' : Fin (t (ψ₀ m)), n (ψ₀ m) idx' = n (ψ₀ m) idx := ⟨idx, rfl⟩
        have hch : Classical.choose hex = idx := (hn_mono (ψ₀ m)).injective (Classical.choose_spec hex)
        simp only [a_orig, ite_eq_right hgt, dite_eq_left hex, hch]
    rw [← hall_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ℓ hℓ hnot => ?_
    have ha0 : a_orig m ℓ = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hℓ, hne⟩)
    simp [ha0]
  have hS₀_r : ∀ m, r ∈ S₀ m := fun m => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_self r)), ?_⟩
    simp only [a_orig, le_rfl, ↓reduceIte, hap_r m]
    exact inv_ne_zero (bochner_leadingCoeff_ne_zero hsys r)
  have hS₀_card : ∀ m, (S₀ m).card ≤ D + 1 + s := fun m => by
    calc (S₀ m).card ≤ (S₀_all m).card := Finset.card_filter_le _ _
      _ ≤ (Finset.range (r + 1)).card + ((Finset.univ : Finset (Fin (t (ψ₀ m)))).image (n (ψ₀ m))).card :=
          Finset.card_union_le _ _
      _ ≤ (r + 1) + t (ψ₀ m) := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left (Finset.card_image_le.trans_eq (Fintype.card_fin _)) _
      _ ≤ D + 1 + s := by have := hts (ψ₀ m); omega
  have hcnt₀ : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ (m : ℕ) in atTop,
      rootCountInBall (∑ ℓ ∈ S₀ m, Polynomial.C (a_orig m ℓ) * (e ℓ).map (algebraMap ℝ ℂ)) 0 ρ ≤ r - 1 := by
    intro ρ _
    obtain ⟨N, hN⟩ := exists_nat_gt ρ
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    rw [← hF_eq m]
    have hle : ρ ≤ (Nat.cast (ψ₀ m) : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ (Nat.cast (ψ₀ m) : ℝ) := by exact_mod_cast hm.trans (hψ₀_mono.id_le m)
      linarith
    exact (rootCountInBall_mono hle).trans (by rw [← hψ₀_r m]; exact hcnt_bad (ψ₀ m))
  -- Main induction on support size bound M : ℕ!
  have hstrip : ∀ M : ℕ,
      ∀ (S : ℕ → Finset ℕ) (a_base μ : ℕ → ℕ → ℂ),
        (∀ m, (S m).card ≤ M) →
        (∀ m, r ∈ S m) →
        (∀ m, ∀ ℓ ∈ S m, a_base m ℓ ≠ 0) →
        (∀ m, a_base m r = ((e r).leadingCoeff : ℂ)⁻¹) →
        (∀ m, ∀ ℓ ≤ r, ‖a_base m ℓ‖ ≤ C_B) →
        (∀ m, ∀ ℓ ∈ S m, μ m ℓ ≠ 0) →
        (∀ ℓ : ℕ, Tendsto (fun m => μ m ℓ) atTop (𝓝 1)) →
        (∀ ρ : ℝ, 0 < ρ → ∀ᶠ (m : ℕ) in atTop,
          rootCountInBall
            (∑ ℓ ∈ S m, Polynomial.C (μ m ℓ * a_base m ℓ) * (e ℓ).map (algebraMap ℝ ℂ)) 0 ρ ≤ r - 1) →
        False := by
    intro M
    induction M with
    | zero =>
      intro S _ _ hcard hr_in _ _ _ _ _ _
      have hpos : 0 < (S 0).card := Finset.card_pos.mpr ⟨r, hr_in 0⟩
      have h0 := hcard 0
      omega
    | succ M ih =>
      intro S a_base μ hcard hr_in ha_ne ha_r ha_bd hμ_ne hμ_lim hcnt_S
      have hSne : ∀ m, (S m).Nonempty := fun m => ⟨r, hr_in m⟩
      by_cases hbdd : ∃ N : ℕ, ∀ m, (S m).max' (hSne m) ≤ N
      · -- Case 1: Bounded surviving block! Fix B_set ⊆ range (N + 1) and contradict via Rouché!
        obtain ⟨N, hN⟩ := hbdd
        let P_fin : Finset (Finset ℕ) := (Finset.range (N + 1)).powerset
        have hS_in : ∀ m, S m ∈ P_fin := fun m => by
          rw [Finset.mem_powerset]
          intro ℓ hℓ
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_max' (S m) ℓ hℓ).trans (hN m)))
        obtain ⟨B_sub, hB_inf⟩ := Finite.exists_infinite_fiber
          (fun m : ℕ => (⟨S m, hS_in m⟩ : {B // B ∈ P_fin}))
        let B_set : Finset ℕ := B_sub.val
        have hB_step : ∀ K : ℕ, ∃ m > K, S m = B_set := fun K => by
          obtain ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hB_inf).exists_gt K
          exact ⟨m, hgt, congrArg Subtype.val hm⟩
        choose next_B hnext_B_gt hnext_B_eq using hB_step
        let φ_B : ℕ → ℕ := Nat.rec (next_B 0) (fun _ prev => next_B prev)
        have hφB_mono : StrictMono φ_B := strictMono_nat_of_lt_succ fun k => hnext_B_gt (φ_B k)
        have hSB : ∀ m, S (φ_B m) = B_set := fun m => match m with
          | 0 => hnext_B_eq 0 | m + 1 => hnext_B_eq (φ_B m)
        have hr_B : r ∈ B_set := hSB 0 ▸ hr_in (φ_B 0)
        have hBne : B_set.Nonempty := ⟨r, hr_B⟩
        -- Normalize a_base (φ_B m) on B_set by W m = max_{ℓ ∈ B_set} ‖a_base (φ_B m) ℓ‖ ≥ ‖(lc e_r)⁻¹‖ > 0
        have hex_W : ∀ m, ∃ ℓ_max ∈ B_set,
            ∀ ℓ ∈ B_set, ‖a_base (φ_B m) ℓ‖ ≤ ‖a_base (φ_B m) ℓ_max‖ := fun m =>
          Finset.exists_max_image B_set (fun ℓ => ‖a_base (φ_B m) ℓ‖) hBne
        choose ℓ_max hℓmax_mem hℓmax_le using hex_W
        let W : ℕ → ℝ := fun m => ‖a_base (φ_B m) (ℓ_max m)‖
        have hW_low : ∀ m, ‖((e r).leadingCoeff : ℂ)⁻¹‖ ≤ W m := fun m => by
          have h := hℓmax_le m r hr_B
          rwa [ha_r (φ_B m)] at h
        have hW_pos : ∀ m, 0 < W m := fun m =>
          (norm_pos_iff.mpr (inv_ne_zero (bochner_leadingCoeff_ne_zero hsys r))).trans_le (hW_low m)
        -- Extract subsequence where normalized vector (a_base (φ_B m) ℓ / W m)_{ℓ ∈ B_set} converges
        let u : ℕ → (B_set → ℂ) := fun m ℓ => a_base (φ_B m) ℓ.val / (W m : ℂ)
        have hu_mem : ∀ m, u m ∈ Set.pi Set.univ (fun _ : B_set => closedBall (0 : ℂ) 1) := by
          intro m ℓ _
          rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW_pos m)]
          exact (div_le_one (hW_pos m)).mpr (hℓmax_le m ℓ.val ℓ.property)
        have hcomp_B : IsCompact (Set.pi Set.univ (fun _ : B_set => closedBall (0 : ℂ) 1)) :=
          isCompact_univ_pi fun _ => isCompact_closedBall 0 1
        obtain ⟨u_lim, _, τ, hτ_mono, hu_lim⟩ := hcomp_B.tendsto_subseq hu_mem
        have hu_coord : ∀ ℓ : B_set, Tendsto (fun m => u (τ m) ℓ) atTop (𝓝 (u_lim ℓ)) := fun ℓ =>
          (continuous_apply ℓ).continuousAt.tendsto.comp hu_lim
        -- Further pigeonhole on ℓ_max (τ m) ∈ B_set to witness ‖u_lim ℓ_star‖ = 1!
        obtain ⟨ℓ_star, hℓstar_inf⟩ := Finite.exists_infinite_fiber
          (fun m : ℕ => (⟨ℓ_max (τ m), hℓmax_mem (τ m)⟩ : B_set))
        have hℓ_step : ∀ K : ℕ, ∃ m > K, ℓ_max (τ m) = ℓ_star.val := fun K => by
          obtain ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hℓstar_inf).exists_gt K
          exact ⟨m, hgt, congrArg Subtype.val hm⟩
        choose next_ℓ hnext_ℓ_gt hnext_ℓ_eq using hℓ_step
        let η_sub : ℕ → ℕ := Nat.rec (next_ℓ 0) (fun _ prev => next_ℓ prev)
        have hη_mono : StrictMono η_sub := strictMono_nat_of_lt_succ fun k => hnext_ℓ_gt (η_sub k)
        have hu_star_norm : ‖u_lim ℓ_star‖ = 1 := by
          have hnorm_lim : Tendsto (fun m => ‖u (τ (η_sub m)) ℓ_star‖) atTop (𝓝 ‖u_lim ℓ_star‖) :=
            (hu_coord ℓ_star).norm.comp hη_mono.tendsto_atTop
          have hconst1 : (fun m => ‖u (τ (η_sub m)) ℓ_star‖) = fun _ => (1 : ℝ) := by
            ext m
            have heq : ℓ_max (τ (η_sub m)) = ℓ_star.val := by
              cases m with
              | zero => exact hnext_ℓ_eq 0
              | succ m => exact hnext_ℓ_eq (η_sub m)
            dsimp only [u, W]
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW_pos _), ← heq]
            exact div_self (hW_pos _).ne'
          rw [hconst1] at hnorm_lim
          exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
        -- Define limit polynomial g_lim = ∑ ℓ ∈ B_set, C (a_hat ℓ) * e_ℓ and show natDegree g_lim ≥ r!
        let a_hat : ℕ → ℂ := fun ℓ => if h : ℓ ∈ B_set then u_lim ⟨ℓ, h⟩ else 0
        let g_lim : Polynomial ℂ := ∑ ℓ ∈ B_set, Polynomial.C (a_hat ℓ) * (e ℓ).map (algebraMap ℝ ℂ)
        have ha_hat_ne : ∃ ℓ ∈ B_set, a_hat ℓ ≠ 0 :=
          ⟨ℓ_star.val, ℓ_star.property, by
            simp only [a_hat, dite_eq_left ℓ_star.property]
            exact norm_pos_iff.mp (by linarith [hu_star_norm])⟩
        have hg_ne_and_deg := bochner_sum_ne_zero hsys B_set a_hat ha_hat_ne
        have hg_ne : g_lim ≠ 0 := hg_ne_and_deg.1
        have hg_deg_ge_r : r ≤ g_lim.natDegree := by
          by_cases hW_unbdd : Tendsto (fun m => W (τ m)) atTop atTop
          · -- W → ∞ ⇒ a_hat ℓ = 0 for all ℓ ≤ r, so ℓ_star.val > r!
            have hstar_gt : r < ℓ_star.val := by
              by_contra hle
              push Not at hle
              have hlim0 : Tendsto (fun m => ‖u (τ m) ℓ_star‖) atTop (𝓝 0) := by
                have hzero : Tendsto (fun m => C_B / W (τ m)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop hW_unbdd
                refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hzero
                dsimp only [u]
                rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW_pos _)]
                exact div_le_div_of_nonneg_right (ha_bd (φ_B (τ m)) ℓ_star.val hle) (hW_pos _).le
              have h0 := tendsto_nhds_unique (hu_coord ℓ_star).norm hlim0
              linarith [hu_star_norm]
            have ha_star_ne : a_hat ℓ_star.val ≠ 0 := by
              simp only [a_hat, dite_eq_left ℓ_star.property]
              exact norm_pos_iff.mp (by linarith [hu_star_norm])
            exact hstar_gt.le.trans (hg_ne_and_deg.2 ℓ_star.val ℓ_star.property ha_star_ne)
          · -- W has a bounded subsequence ⇒ a_hat r ≠ 0 ⇒ deg g_lim ≥ r!
            rw [Filter.tendsto_atTop] at hW_unbdd
            push Not at hW_unbdd
            obtain ⟨W_bd, hfreq_W⟩ := hW_unbdd
            have ha_r_ne : a_hat r ≠ 0 := by
              intro h0
              have hlim0 : Tendsto (fun m => ‖u (τ m) ⟨r, hr_B⟩‖) atTop (𝓝 0) := by
                have h := (hu_coord ⟨r, hr_B⟩).norm
                have hu0 : u_lim ⟨r, hr_B⟩ = 0 := by simpa [a_hat, dite_eq_left hr_B] using h0
                rwa [hu0, norm_zero] at h
              let c_r : ℝ := ‖((e r).leadingCoeff : ℂ)⁻¹‖
              have hc_r : 0 < c_r := norm_pos_iff.mpr (inv_ne_zero (bochner_leadingCoeff_ne_zero hsys r))
              have hW_bd_pos : 0 < max W_bd 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
                (hlim0.eventually (Metric.ball_mem_nhds 0 (div_pos hc_r hW_bd_pos)))
              obtain ⟨m, hm_ge, hm_lt⟩ := (Filter.frequently_atTop.mp hfreq_W) m₀
              have h1 := hm₀ m hm_ge
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
              have h2 : c_r / max W_bd 1 ≤ ‖u (τ m) ⟨r, hr_B⟩‖ := by
                dsimp only [u]
                rw [ha_r (φ_B (τ m)), norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW_pos _)]
                exact div_le_div_of_nonneg_left hc_r.le (hW_pos _) (hm_lt.le.trans (le_max_left _ _))
              linarith
            exact hg_ne_and_deg.2 r hr_B ha_r_ne
        -- Choose ρ₁ larger than all roots of g_lim and apply Rouché!
        let ρ₁ : ℝ := 1 + (g_lim.roots.map norm).sum
        have hρ₁ : 0 < ρ₁ := by
          dsimp only [ρ₁]
          have : 0 ≤ (g_lim.roots.map norm).sum :=
            Multiset.sum_nonneg (fun x hx => by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg z)
          linarith
        have hall_roots_in : ∀ z ∈ g_lim.roots, ‖z‖ < ρ₁ := fun z hz => by
          have hle : ‖z‖ ≤ (g_lim.roots.map norm).sum := by
            have hmem : ‖z‖ ∈ g_lim.roots.map norm := Multiset.mem_map_of_mem norm hz
            have hnonneg : ∀ x ∈ g_lim.roots.map norm, (0 : ℝ) ≤ x := fun x hx => by
              obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg w
            obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem hmem
            rw [hs', Multiset.sum_cons]
            have hsum0 : 0 ≤ s'.sum := Multiset.sum_nonneg fun x hx => hnonneg x (hs' ▸ Multiset.mem_cons_of_mem hx)
            linarith
          dsimp only [ρ₁]; linarith
        have hg_count : rootCountInBall g_lim 0 ρ₁ = g_lim.natDegree := by
          unfold rootCountInBall
          have hfilt : g_lim.roots.filter (fun z : ℂ => ‖z - 0‖ < ρ₁) = g_lim.roots := by
            rw [Multiset.filter_eq_self]
            intro z hz; simpa using hall_roots_in z hz
          rw [hfilt]
          exact (IsAlgClosed.splits g_lim).natDegree_eq_card_roots.symm
        have hg_sph_ne : ∀ z ∈ sphere (0 : ℂ) ρ₁, g_lim.eval z ≠ 0 := fun z hz h0 => by
          have hmem : z ∈ g_lim.roots := (Polynomial.mem_roots hg_ne).mpr h0
          have hlt := hall_roots_in z hmem
          have heq : ‖z‖ = ρ₁ := by simpa [mem_sphere_iff_norm] using hz
          linarith
        obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ₁).exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr hρ₁.le) (Polynomial.continuous g_lim).norm.continuousOn
        let η_g : ℝ := ‖g_lim.eval z_min‖
        have hη_g : 0 < η_g := norm_pos_iff.mpr (hg_sph_ne z_min hz_min)
        -- Uniform convergence g_filt (φ_B (τ m)) / W (τ m) → g_lim on sphere 0 ρ₁
        let g_scaled : ℕ → Polynomial ℂ := fun m =>
          Polynomial.C ((W (τ m) : ℂ)⁻¹) *
            ∑ ℓ ∈ S (φ_B (τ m)), Polynomial.C (μ (φ_B (τ m)) ℓ * a_base (φ_B (τ m)) ℓ) * (e ℓ).map (algebraMap ℝ ℂ)
        have hconv_sph : ∀ᶠ (m : ℕ) in atTop,
            ∀ z ∈ sphere (0 : ℂ) ρ₁, ‖(g_scaled m).eval z - g_lim.eval z‖ < ‖g_lim.eval z‖ := by
          -- Bound each ‖(e ℓ).eval z‖ on sphere 0 ρ₁
          have he_bd : ∀ ℓ : ℕ, ∃ Me : ℝ, 0 ≤ Me ∧ ∀ z ∈ sphere (0 : ℂ) ρ₁,
              ‖((e ℓ).map (algebraMap ℝ ℂ)).eval z‖ ≤ Me := fun ℓ => by
            obtain ⟨M0, hM0, hM⟩ := poly_iter_deriv_bound (isCompact_sphere (0 : ℂ) ρ₁) ((e ℓ).map (algebraMap ℝ ℂ)) 0
            exact ⟨M0, hM0, fun z hz => by simpa using hM 0 le_rfl z hz⟩
          choose Me hMe0 hMe using he_bd
          let C_e : ℝ := 1 + ∑ ℓ ∈ B_set, Me ℓ
          have hCe_pos : 0 < C_e := by
            dsimp only [C_e]; linarith [Finset.sum_nonneg fun ℓ (_ : ℓ ∈ B_set) => hMe0 ℓ]
          have hcoeff_ev : ∀ᶠ (m : ℕ) in atTop, ∀ ℓ ∈ B_set,
              ‖μ (φ_B (τ m)) ℓ * (a_base (φ_B (τ m)) ℓ / (W (τ m) : ℂ)) - a_hat ℓ‖ < η_g / C_e := by
            rw [Filter.eventually_all_finset]
            intro ℓ hℓ
            have hlim_ℓ : Tendsto (fun m => μ (φ_B (τ m)) ℓ * (a_base (φ_B (τ m)) ℓ / (W (τ m) : ℂ)))
                atTop (𝓝 (a_hat ℓ)) := by
              have h1 := (hμ_lim ℓ).comp (hφB_mono.comp hτ_mono).tendsto_atTop
              have h2 := hu_coord ⟨ℓ, hℓ⟩
              have h3 := h1.mul h2
              rw [one_mul] at h3
              simpa [a_hat, dite_eq_left hℓ] using h3
            filter_upwards [hlim_ℓ.eventually (Metric.ball_mem_nhds (a_hat ℓ) (div_pos hη_g hCe_pos))] with m hm
            simpa [dist_eq_norm] using hm
          filter_upwards [hcoeff_ev] with m hm z hz
          have hdiff_eq : (g_scaled m).eval z - g_lim.eval z =
              ∑ ℓ ∈ B_set, (μ (φ_B (τ m)) ℓ * (a_base (φ_B (τ m)) ℓ / (W (τ m) : ℂ)) - a_hat ℓ) *
                ((e ℓ).map (algebraMap ℝ ℂ)).eval z := by
            dsimp only [g_scaled, g_lim]
            rw [hSB (τ m), eval_mul, eval_C]
            change ((W (τ m) : ℂ)⁻¹) * (Polynomial.evalRingHom z) (∑ ℓ ∈ B_set, _) -
              (Polynomial.evalRingHom z) (∑ ℓ ∈ B_set, _) = _
            rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            change ((W (τ m) : ℂ)⁻¹) * (Polynomial.C _ * (e ℓ).map (algebraMap ℝ ℂ)).eval z -
              (Polynomial.C _ * (e ℓ).map (algebraMap ℝ ℂ)).eval z = _
            simp only [eval_mul, eval_C, div_eq_mul_inv]; ring
          rw [hdiff_eq]
          have hgz_ge : η_g ≤ ‖g_lim.eval z‖ := hmin hz
          calc ‖∑ ℓ ∈ B_set, _‖
              ≤ ∑ ℓ ∈ B_set, ‖(μ (φ_B (τ m)) ℓ * (a_base (φ_B (τ m)) ℓ / (W (τ m) : ℂ)) - a_hat ℓ) *
                  ((e ℓ).map (algebraMap ℝ ℂ)).eval z‖ := norm_sum_le _ _
            _ ≤ ∑ ℓ ∈ B_set, (η_g / C_e) * Me ℓ := by
                refine Finset.sum_le_sum fun ℓ hℓ => ?_
                rw [norm_mul]
                exact mul_le_mul (hm ℓ hℓ).le (hMe ℓ z hz) (norm_nonneg _) (by positivity)
            _ = (η_g / C_e) * ∑ ℓ ∈ B_set, Me ℓ := (Finset.mul_sum _ _ _).symm
            _ < (η_g / C_e) * C_e := by
                apply mul_lt_mul_of_pos_left _ (div_pos hη_g hCe_pos)
                dsimp only [C_e]; linarith
            _ = η_g := div_mul_cancel₀ _ hCe_pos.ne'
            _ ≤ ‖g_lim.eval z‖ := hgz_ge
        have hcnt_ev := (hφB_mono.comp hτ_mono).tendsto_atTop.eventually (hcnt_S ρ₁ hρ₁)
        obtain ⟨m, hm_rouche, hm_cnt⟩ := (hconv_sph.and hcnt_ev).exists
        have hrouche := polynomial_rouche hρ₁ hm_rouche
        dsimp only [g_scaled] at hrouche
        rw [rootCountInBall_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hW_pos _).ne')),
          hg_count] at hrouche
        change rootCountInBall
          (∑ ℓ ∈ S (φ_B (τ m)), Polynomial.C (μ (φ_B (τ m)) ℓ * a_base (φ_B (τ m)) ℓ) * (e ℓ).map (algebraMap ℝ ℂ))
          0 ρ₁ ≤ r - 1 at hm_cnt
        omega
      · -- Case 2: Unbounded max active index! Apply lem_2_1_group_filter to strictly reduce support size!
        push Not at hbdd
        -- Extract subsequence ψ₁ along which (S (ψ₁ m)).max' → ∞
        have hstep_u : ∀ (k : ℕ) (prev : ℕ), ∃ m > prev, k + (∑ i ∈ Finset.range (prev + 1), (S i).max' (hSne i)) < (S m).max' (hSne m) := by
          intro k prev
          obtain ⟨m, hm⟩ := hbdd (k + ∑ i ∈ Finset.range (prev + 1), (S i).max' (hSne i))
          refine ⟨m, ?_, hm⟩
          by_contra hle
          push Not at hle
          have hle_sum : (S m).max' (hSne m) ≤ ∑ i ∈ Finset.range (prev + 1), (S i).max' (hSne i) :=
            Finset.single_le_sum (f := fun i => (S i).max' (hSne i)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
          omega
        choose next_u hnext_u_gt hnext_u_big using hstep_u
        let ψ₁ : ℕ → ℕ := Nat.rec (next_u 0 0) (fun k prev => next_u (k + 1) prev)
        have hψ₁_mono : StrictMono ψ₁ := strictMono_nat_of_lt_succ fun k => hnext_u_gt (k + 1) (ψ₁ k)
        have hψ₁_lim : Tendsto (fun m => (S (ψ₁ m)).max' (hSne (ψ₁ m))) atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro N
          refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
          cases m with
          | zero =>
            have hN0 : N = 0 := Nat.le_zero.mp hm
            subst hN0; exact Nat.zero_le _
          | succ m =>
            have h := hnext_u_big (m + 1) (ψ₁ m)
            change N ≤ (S (next_u (m + 1) (ψ₁ m))).max' _
            omega
        -- Pigeonhole on (S (ψ₁ m)).card ≤ M + 1 to fix exact cardinality M₀ (1 ≤ M₀ ≤ M + 1)
        obtain ⟨M_fin, hM_inf⟩ := Finite.exists_infinite_fiber
          (fun m : ℕ => (⟨(S (ψ₁ m)).card, Nat.lt_succ_of_le (hcard (ψ₁ m))⟩ : Fin (M + 2)))
        let M₀ : ℕ := M_fin.val
        have hM₀_le : M₀ ≤ M + 1 := Nat.lt_succ_iff.mp M_fin.isLt
        have hM_step : ∀ K : ℕ, ∃ m > K, (S (ψ₁ m)).card = M₀ := fun K => by
          obtain ⟨m, hm, hgt⟩ := (Set.infinite_coe_iff.mp hM_inf).exists_gt K
          exact ⟨m, hgt, congrArg Fin.val hm⟩
        choose next_M hnext_M_gt hnext_M_eq using hM_step
        let ψ₂ : ℕ → ℕ := Nat.rec (next_M 0) (fun _ prev => next_M prev)
        have hψ₂_mono : StrictMono ψ₂ := strictMono_nat_of_lt_succ fun k => hnext_M_gt (ψ₂ k)
        let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
        have hψ_mono : StrictMono ψ := hψ₁_mono.comp hψ₂_mono
        have hS_card_eq : ∀ m, (S (ψ m)).card = M₀ := fun m => match m with
          | 0 => hnext_M_eq 0 | m + 1 => hnext_M_eq (ψ₂ m)
        have hM₀_ge1 : 1 ≤ M₀ := by
          have : 0 < (S (ψ 0)).card := Finset.card_pos.mpr (hSne (ψ 0))
          rw [hS_card_eq 0] at this; omega
        -- Order elements of S (ψ m) strictly via orderEmbOfFin
        let ν_seq : ℕ → Fin M₀ → ℕ := fun m => (S (ψ m)).orderEmbOfFin (hS_card_eq m)
        let a_seq : ℕ → Fin M₀ → ℂ := fun m j => μ (ψ m) (ν_seq m j) * a_base (ψ m) (ν_seq m j)
        have hν_mono : ∀ m, StrictMono (ν_seq m) := fun m => (S (ψ m)).orderEmbOfFin (hS_card_eq m) |>.strictMono
        have hν_mem : ∀ m j, ν_seq m j ∈ S (ψ m) := fun m j => Finset.orderEmbOfFin_mem _ _ j
        have ha_seq_ne : ∀ m j, a_seq m j ≠ 0 := fun m j =>
          mul_ne_zero (hμ_ne (ψ m) _ (hν_mem m j)) (ha_ne (ψ m) _ (hν_mem m j))
        have hν_sum : ∀ m,
            ∑ j : Fin M₀, Polynomial.C (a_seq m j) * (e (ν_seq m j)).map (algebraMap ℝ ℂ) =
            ∑ ℓ ∈ S (ψ m), Polynomial.C (μ (ψ m) ℓ * a_base (ψ m) ℓ) * (e ℓ).map (algebraMap ℝ ℂ) := by
          intro m
          have hrange : (Finset.univ : Finset (Fin M₀)).image (ν_seq m) = S (ψ m) := by
            ext ℓ
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, rfl⟩; exact hν_mem m j
            · intro hℓ
              have hmem : ℓ ∈ Set.range ((S (ψ m)).orderEmbOfFin (hS_card_eq m)) := by
                rw [Finset.range_orderEmbOfFin]; exact hℓ
              exact hmem
          rw [← hrange, Finset.sum_image (fun i _ j _ h => (hν_mono m).injective h)]
        have hr_in_ν : ∀ m, ∃ j : Fin M₀, ν_seq m j = r := fun m => by
          have hmem : r ∈ Set.range ((S (ψ m)).orderEmbOfFin (hS_card_eq m)) := by
            rw [Finset.range_orderEmbOfFin]; exact hr_in (ψ m)
          exact hmem
        have hν_top : ∀ m, ν_seq m ⟨M₀ - 1, by omega⟩ = (S (ψ m)).max' (hSne (ψ m)) := fun m => by
          apply le_antisymm
          · exact Finset.le_max' (S (ψ m)) _ (hν_mem m _)
          · obtain ⟨j, hj⟩ : ∃ j : Fin M₀, ν_seq m j = (S (ψ m)).max' (hSne (ψ m)) := by
              have hmem : (S (ψ m)).max' (hSne (ψ m)) ∈ Set.range ((S (ψ m)).orderEmbOfFin (hS_card_eq m)) := by
                rw [Finset.range_orderEmbOfFin]; exact Finset.max'_mem _ _
              exact hmem
            rw [← hj]
            exact (hν_mono m).monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
        have hΛ_lim_ν : Tendsto (fun m => lam (ν_seq m ⟨M₀ - 1, by omega⟩)) atTop atTop := by
          simp_rw [hν_top]
          exact (bochner_lam_tendsto_atTop hsys).comp (hψ₁_lim.comp hψ₂_mono.tendsto_atTop)
        have hcnt_ν : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ (m : ℕ) in atTop,
            rootCountInBall (∑ j : Fin M₀, Polynomial.C (a_seq m j) * (e (ν_seq m j)).map (algebraMap ℝ ℂ))
              0 ρ ≤ r - 1 := fun ρ hρ => by
          simp_rw [hν_sum]
          exact hψ_mono.tendsto_atTop.eventually (hcnt_S ρ hρ)
        -- Apply Lemma 2.1 (lem_2_1_group_filter)!
        obtain ⟨φ_g, J, hφg_mono, hJ_ne, hJ_r, hJ_lam, hJ_cnt⟩ :=
          lem_2_1_group_filter hsys hr_ge1 hM₀_ge1 ν_seq a_seq hν_mono ha_seq_ne hr_in_ν hΛ_lim_ν hcnt_ν
        -- Build new strictly smaller support S_new m of size M₀ - J.card ≤ M!
        let S_new : ℕ → Finset ℕ := fun m => (Finset.univ \ J).image (ν_seq (φ_g m))
        let μ_step : ℕ → ℕ → ℂ := fun m ℓ =>
          ∏ i ∈ J, (1 - (lam ℓ : ℂ) / (lam (ν_seq (φ_g m) i) : ℂ))
        let μ_new : ℕ → ℕ → ℂ := fun m ℓ => μ (ψ (φ_g m)) ℓ * μ_step m ℓ
        have hS_new_card : ∀ m, (S_new m).card ≤ M := fun m => by
          have h1 : (S_new m).card ≤ (Finset.univ \ J).card := Finset.card_image_le
          have h2 : (Finset.univ \ J).card = M₀ - J.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hJ_pos_card : 1 ≤ J.card := Finset.card_pos.mpr hJ_ne
          omega
        have hS_new_r : ∀ m, r ∈ S_new m := fun m => by
          obtain ⟨j, hjnotJ, hjr⟩ := hJ_r m
          exact Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnotJ⟩, hjr⟩
        have hS_new_sub : ∀ m, S_new m ⊆ S (ψ (φ_g m)) := fun m ℓ hℓ => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hℓ
          exact hν_mem (φ_g m) j
        have hμ_new_ne : ∀ m, ∀ ℓ ∈ S_new m, μ_new m ℓ ≠ 0 := fun m ℓ hℓ => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hℓ
          have hjnotJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
          refine mul_ne_zero (hμ_ne (ψ (φ_g m)) _ (hν_mem (φ_g m) j)) ?_
          dsimp only [μ_step]
          rw [Finset.prod_ne_zero_iff]
          intro i hi
          have hne_ij : j ≠ i := fun h => hjnotJ (h ▸ hi)
          have hne_ν : ν_seq (φ_g m) j ≠ ν_seq (φ_g m) i := (hν_mono (φ_g m)).injective.ne hne_ij
          have hne_lam : lam (ν_seq (φ_g m) j) ≠ lam (ν_seq (φ_g m) i) :=
            (bochner_lam_strictMono hsys).injective.ne hne_ν
          have hi_pos : (lam (ν_seq (φ_g m) i) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr ((hJ_lam i hi).1 m).ne'
          intro h0
          have hdiv1 : (lam (ν_seq (φ_g m) j) : ℂ) / (lam (ν_seq (φ_g m) i) : ℂ) = 1 :=
            (sub_eq_zero.mp h0).symm
          have heqC : (lam (ν_seq (φ_g m) j) : ℂ) = (lam (ν_seq (φ_g m) i) : ℂ) := by
            rwa [div_eq_one_iff_eq hi_pos] at hdiv1
          exact hne_lam (Complex.ofReal_injective heqC)
        have hμ_new_lim : ∀ ℓ : ℕ, Tendsto (fun m => μ_new m ℓ) atTop (𝓝 1) := fun ℓ => by
          have h1 : Tendsto (fun m => μ (ψ (φ_g m)) ℓ) atTop (𝓝 1) :=
            (hμ_lim ℓ).comp (hψ_mono.comp hφg_mono).tendsto_atTop
          have h2 : Tendsto (fun m => μ_step m ℓ) atTop (𝓝 1) := by
            have hprod : Tendsto (fun m => ∏ i ∈ J, (1 - (lam ℓ : ℂ) / (lam (ν_seq (φ_g m) i) : ℂ)))
                atTop (𝓝 (∏ _i ∈ J, (1 : ℂ))) := by
              refine finset_prod_tendsto J fun i hi => ?_
              have hdiv0 : Tendsto (fun m => (lam ℓ : ℂ) / (lam (ν_seq (φ_g m) i) : ℂ)) atTop (𝓝 0) := by
                have hreal : Tendsto (fun m => lam ℓ / lam (ν_seq (φ_g m) i)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop (hJ_lam i hi).2
                have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
                rw [Complex.ofReal_zero] at hC
                exact hC.congr fun m => by simp [Function.comp_apply]
              simpa using tendsto_const_nhds.sub hdiv0
            simpa using hprod
          simpa using h1.mul h2
        have hcnt_new : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ (m : ℕ) in atTop,
            rootCountInBall
              (∑ ℓ ∈ S_new m, Polynomial.C (μ_new m ℓ * a_base (ψ (φ_g m)) ℓ) * (e ℓ).map (algebraMap ℝ ℂ))
              0 ρ ≤ r - 1 := by
          intro ρ hρ
          filter_upwards [hJ_cnt ρ hρ] with m hm
          have hsum_eq :
              ∑ ℓ ∈ S_new m, Polynomial.C (μ_new m ℓ * a_base (ψ (φ_g m)) ℓ) * (e ℓ).map (algebraMap ℝ ℂ) =
              ∑ j ∈ Finset.univ \ J,
                Polynomial.C (a_seq (φ_g m) j *
                  ∏ i ∈ J, (1 - (lam (ν_seq (φ_g m) j) : ℂ) / (lam (ν_seq (φ_g m) i) : ℂ))) *
                (e (ν_seq (φ_g m) j)).map (algebraMap ℝ ℂ) := by
            dsimp only [S_new]
            rw [Finset.sum_image (fun i _ j _ h => (hν_mono (φ_g m)).injective h)]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [μ_new, μ_step, a_seq]
            congr 2; ring
          rw [hsum_eq]
          exact hm
        exact ih S_new (fun m => a_base (ψ (φ_g m))) μ_new hS_new_card hS_new_r
          (fun m ℓ hℓ => ha_ne (ψ (φ_g m)) ℓ (hS_new_sub m hℓ))
          (fun m => ha_r (ψ (φ_g m)))
          (fun m ℓ hℓ => ha_bd (ψ (φ_g m)) ℓ hℓ)
          hμ_new_ne hμ_new_lim hcnt_new
  -- Invoke hstrip on (D + 1 + s, S₀, a_orig, 1)!
  exact hstrip (D + 1 + s) S₀ a_orig (fun _ _ => 1) hS₀_card hS₀_r
    (fun m ℓ hℓ => (Finset.mem_filter.mp hℓ).2)
    (fun m => by simp [a_orig, hap_r m])
    (fun m ℓ hℓ => by simp only [a_orig, hℓ, ↓reduceIte]; exact hap_bd m ℓ hℓ)
    (fun _ _ _ => one_ne_zero)
    (fun _ => tendsto_const_nhds)
    (fun ρ hρ => by simpa using hcnt₀ ρ hρ)

end SpechtDisk
