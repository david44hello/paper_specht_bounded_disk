module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import SpechtDisk.BochnerODE

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Annihilator Symbol Split, ODE Grönwall Bounds, Cauchy Lower Bound, and Ratio Powers

Completes the differential-operator engine for Lemma 2.1 (`lem:group-filter`):
1. `elemSymm`: elementary symmetric polynomials of a list `γ : List ℝ` with exact generating
   identity `∑_{k=0}^M σ_{M-k}(γ) x^k = ∏ (x + γ_j)`;
2. `annihilator_symbol_split`: exact expansion of `L_m = ∏_{j} (γ_j I + K⁻² T)` into
   `∑_{k=0}^M σ_{M-k}(γ) A^k K^{-2k} ∂^{2k} + K⁻¹ ∑_{l < 2M} Q_l K^{-l} ∂^l` with uniform
   compact-set bounds on `Q_l` independent of `γ ∈ [0,1]^M` and `K ≥ 1`;
3. `jet_ne_zero_of_ode`: a nonzero polynomial killed by `L_m` has a nonzero `(2M)`-jet
   at any ordinary point `x₀` (`A(x₀) ≠ 0`);
4. `exp_upper_of_annihilator`: ray-plus-circle Grönwall exponential upper bound `‖f(z)‖ ≤ exp(C_ρ K)`
   across zeros of `A`, extended to `closedBall x₀ ρ` by maximum modulus;
5. `cauchy_lower_of_jet_norm`: uniform local lower bound near `x₀` from jet normalization;
6. `ratio_powers_tendsto`: induction `f_m^{(l)} / (K_m^l f_m) → H^l` locally uniformly on open `U`.
-/

noncomputable section

open Polynomial Metric Filter Complex Finset
open scoped Topology

namespace SpechtDisk

/-! ### 1. Elementary symmetric polynomials on lists -/

/-- `elemSymm γ d` is the `d`-th elementary symmetric polynomial of `γ : List ℝ`. -/
def elemSymm : List ℝ → ℕ → ℝ
  | [], d => if d = 0 then 1 else 0
  | a :: l, d => elemSymm l d + if 1 ≤ d then a * elemSymm l (d - 1) else 0

lemma elemSymm_zero (γ : List ℝ) : elemSymm γ 0 = 1 := by
  induction γ with
  | nil => simp [elemSymm]
  | cons a l ih => simp [elemSymm, ih]

lemma elemSymm_eq_zero_of_gt (γ : List ℝ) {d : ℕ} (hd : γ.length < d) : elemSymm γ d = 0 := by
  induction γ generalizing d with
  | nil =>
    simp only [List.length_nil] at hd
    simp [elemSymm, Nat.ne_of_gt hd]
  | cons a l ih =>
    simp only [List.length_cons] at hd
    unfold elemSymm
    have h1 : elemSymm l d = 0 := ih (by omega)
    have h2 : elemSymm l (d - 1) = 0 := ih (by omega)
    rw [h1, h2]; simp

lemma elemSymm_cons (a : ℝ) (l : List ℝ) (d : ℕ) :
    elemSymm (a :: l) d = elemSymm l d + if 1 ≤ d then a * elemSymm l (d - 1) else 0 := rfl

lemma elemSymm_gen_poly (γ : List ℝ) (x : ℂ) :
    (∑ k ∈ Finset.range (γ.length + 1), (elemSymm γ (γ.length - k) : ℂ) * x ^ k) =
      (List.map (fun g : ℝ => x + (g : ℂ)) γ).prod := by
  induction γ with
  | nil => simp [elemSymm]
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, ← ih]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 :
        ∑ k ∈ Finset.range (l.length + 1), x * ((elemSymm l (l.length - k) : ℂ) * x ^ k) =
        ∑ k ∈ Finset.range (l.length + 1 + 1),
          (if 1 ≤ k then (elemSymm l (l.length + 1 - k) : ℂ) else 0) * x ^ k := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hge : 1 ≤ k + 1 := Nat.succ_pos k
      have hsub : l.length + 1 - (k + 1) = l.length - k := by omega
      simp only [hge, ↓reduceIte, hsub, pow_succ]
      ring
    have h2 :
        ∑ k ∈ Finset.range (l.length + 1), (a : ℂ) * ((elemSymm l (l.length - k) : ℂ) * x ^ k) =
        ∑ k ∈ Finset.range (l.length + 1 + 1),
          (if 1 ≤ l.length + 1 - k then (a : ℂ) * (elemSymm l (l.length + 1 - k - 1) : ℂ) else 0) * x ^ k := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, show ¬ 1 ≤ 0 by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkl : k ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hge : 1 ≤ l.length + 1 - k := by omega
      have hsub : l.length + 1 - k - 1 = l.length - k := by omega
      simp only [hge, ↓reduceIte, hsub]
      ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k ≤ l.length + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [elemSymm_cons]
    by_cases hk0 : k = 0
    · subst hk0
      have hgt : elemSymm l (l.length + 1) = 0 := elemSymm_eq_zero_of_gt l (by omega)
      have hge1 : 1 ≤ l.length + 1 := Nat.succ_pos _
      simp [hgt, hge1]
    · have hk1 : 1 ≤ k := by omega
      simp only [hk1, ↓reduceIte, Complex.ofReal_add]
      split_ifs with hd
      · simp only [Complex.ofReal_mul]; ring
      · simp only [Complex.ofReal_zero, add_zero, zero_mul]

lemma elemSymm_tendsto {M : ℕ} {γ : ℕ → Fin M → ℝ} {γ₀ : Fin M → ℝ}
    (hlim : ∀ j : Fin M, Tendsto (fun m => γ m j) atTop (𝓝 (γ₀ j))) (d : ℕ) :
    Tendsto (fun m => elemSymm (List.ofFn (γ m)) d) atTop (𝓝 (elemSymm (List.ofFn γ₀) d)) := by
  induction M generalizing d with
  | zero =>
    simp [elemSymm]
  | succ n ih =>
    have hcons : ∀ (u : Fin (n + 1) → ℝ),
        List.ofFn u = u 0 :: List.ofFn (fun i : Fin n => u i.succ) := fun u => List.ofFn_succ
    simp_rw [hcons, elemSymm]
    have h1 := ih (fun i => hlim i.succ) d
    split_ifs with hd
    · exact h1.add ((hlim 0).mul (ih (fun i => hlim i.succ) (d - 1)))
    · simpa using h1

lemma elemSymm_nonneg_le {γ : List ℝ} (hγ : ∀ g ∈ γ, 0 ≤ g ∧ g ≤ 1) (d : ℕ) :
    0 ≤ elemSymm γ d ∧ elemSymm γ d ≤ (2 : ℝ) ^ γ.length := by
  induction γ generalizing d with
  | nil =>
    unfold elemSymm
    split_ifs <;> norm_num
  | cons a l ih =>
    have ha : 0 ≤ a ∧ a ≤ 1 := hγ a List.mem_cons_self
    have hl : ∀ g ∈ l, 0 ≤ g ∧ g ≤ 1 := fun g hg => hγ g (List.mem_cons_of_mem _ hg)
    have h1 := ih hl d
    have h2 := ih hl (d - 1)
    unfold elemSymm
    simp only [List.length_cons, pow_succ]
    split_ifs
    · constructor
      · nlinarith
      · nlinarith
    · constructor
      · linarith
      · linarith

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ l ∈ Finset.range (2 * n), f l = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

/-! ### 2. Annihilator symbol split (Equations (2.2) & (2.3)) -/

/-- Exact symbol-split for `L = ∏_{g ∈ γ} (g I + K⁻² T)` when `g ∈ [0, 1]` and `K ≥ 1`:
`L p = ∑_{k=0}^M σ_{M-k}(γ) A^k K^{-2k} p^{(2k)} + K⁻¹ ∑_{l < 2M} Q_l K^{-l} p^{(l)}`,
with `‖(Q_l).eval z‖ ≤ C` uniformly on any compact set `Q` independent of `γ ∈ [0, 1]^M` and `K ≥ 1`. -/
theorem annihilator_symbol_split (A B₁ : Polynomial ℝ) (M : ℕ) {Q : Set ℂ} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (γ : List ℝ) (K : ℝ), γ.length = M → (∀ g ∈ γ, 0 ≤ g ∧ g ≤ 1) → 1 ≤ K →
        ∃ R : ℕ → Polynomial ℂ,
          (∀ l < 2 * M, ∀ z ∈ Q, ‖(R l).eval z‖ ≤ C) ∧
          (∀ p : Polynomial ℂ,
            applyPolyOp A B₁ (List.map (fun g : ℝ => ((g : ℂ), ((K : ℂ) ^ 2)⁻¹)) γ) p =
              (∑ k ∈ Finset.range (M + 1),
                Polynomial.C ((elemSymm γ (M - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                  (A.map (algebraMap ℝ ℂ)) ^ k * (Polynomial.derivative^[2 * k] p)) +
              Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * M),
                  R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * (Polynomial.derivative^[l] p)) := by
  let A_C : Polynomial ℂ := A.map (algebraMap ℝ ℂ)
  let B_C : Polynomial ℂ := B₁.map (algebraMap ℝ ℂ)
  have hstrong : ∀ m : ℕ, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (γ : List ℝ) (K : ℝ), γ.length = m → (∀ g ∈ γ, 0 ≤ g ∧ g ≤ 1) → 1 ≤ K →
        ∃ R : ℕ → Polynomial ℂ,
          (∀ l, 2 * m ≤ l → R l = 0) ∧
          (∀ i ≤ j, ∀ l, ∀ z ∈ Q, ‖(Polynomial.derivative^[i] (R l)).eval z‖ ≤ C) ∧
          (∀ p : Polynomial ℂ,
            applyPolyOp A B₁ (List.map (fun g : ℝ => ((g : ℂ), ((K : ℂ) ^ 2)⁻¹)) γ) p =
              (∑ k ∈ Finset.range (m + 1),
                Polynomial.C ((elemSymm γ (m - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                  A_C ^ k * (Polynomial.derivative^[2 * k] p)) +
              Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * m),
                  R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * (Polynomial.derivative^[l] p)) := by
    intro m
    induction m with
    | zero =>
      intro j
      refine ⟨0, le_rfl, fun γ K hlen _ _ => ?_⟩
      have hnil : γ = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨fun _ => 0, fun _ _ => rfl, fun i _ _ _ _ => ?_, fun p => ?_⟩
      · simp [Function.iterate_fixed (derivative_zero (R := ℂ))]
      · simp [applyPolyOp, elemSymm]
    | succ m ih =>
      intro j
      obtain ⟨C_prev, hC_prev0, hprev⟩ := ih (j + 2)
      -- Uniform derivative bounds on the finitely many fixed polynomials for k ≤ m
      have hMain0 : ∀ k : ℕ, ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ i ≤ j, ∀ z ∈ Q,
          ‖(Polynomial.derivative^[i] (bochnerOpC A B₁ (A_C ^ k))).eval z‖ ≤ M0 := fun k =>
        poly_iter_deriv_bound hQ (bochnerOpC A B₁ (A_C ^ k)) j
      choose M0 hM0_0 hM0 using hMain0
      have hMain1 : ∀ k : ℕ, ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ i ≤ j, ∀ z ∈ Q,
          ‖(Polynomial.derivative^[i] (2 * A_C * (A_C ^ k).derivative + B_C * A_C ^ k)).eval z‖ ≤ M1 := fun k =>
        poly_iter_deriv_bound hQ (2 * A_C * (A_C ^ k).derivative + B_C * A_C ^ k) j
      choose M1 hM1_0 hM1 using hMain1
      let B_main : ℝ := ∑ k ∈ Finset.range (m + 1), (M0 k + M1 k)
      have hB_main0 : 0 ≤ B_main := Finset.sum_nonneg fun k _ => add_nonneg (hM0_0 k) (hM1_0 k)
      -- Uniform product-derivative bounds for i ≤ j
      have hCA_all : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (R : Polynomial ℂ) (B : ℝ),
          (∀ t ≤ i, ∀ z ∈ Q, ‖(Polynomial.derivative^[t] R).eval z‖ ≤ B) →
          ∀ z ∈ Q, ‖(Polynomial.derivative^[i] (A_C * R)).eval z‖ ≤ c * B := fun i =>
        poly_mul_deriv_bound hQ A_C i
      choose CA hCA0 hCA using hCA_all
      have hC2A_all : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (R : Polynomial ℂ) (B : ℝ),
          (∀ t ≤ i, ∀ z ∈ Q, ‖(Polynomial.derivative^[t] R).eval z‖ ≤ B) →
          ∀ z ∈ Q, ‖(Polynomial.derivative^[i] (2 * A_C * R)).eval z‖ ≤ c * B := fun i =>
        poly_mul_deriv_bound hQ (2 * A_C) i
      choose C2A hC2A0 hC2A using hC2A_all
      have hCB_all : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ (R : Polynomial ℂ) (B : ℝ),
          (∀ t ≤ i, ∀ z ∈ Q, ‖(Polynomial.derivative^[t] R).eval z‖ ≤ B) →
          ∀ z ∈ Q, ‖(Polynomial.derivative^[i] (B_C * R)).eval z‖ ≤ c * B := fun i =>
        poly_mul_deriv_bound hQ B_C i
      choose CB hCB0 hCB using hCB_all
      let C_op : ℝ := ∑ i ∈ Finset.range (j + 1), (CA i + C2A i + CB i)
      have hC_op0 : 0 ≤ C_op := Finset.sum_nonneg fun i _ => by linarith [hCA0 i, hC2A0 i, hCB0 i]
      have hCA_le : ∀ i ≤ j, CA i ≤ C_op := fun i hi =>
        (by linarith [hC2A0 i, hCB0 i] : CA i ≤ CA i + C2A i + CB i).trans
          (Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun t => CA t + C2A t + CB t)
            (fun t _ => by linarith [hCA0 t, hC2A0 t, hCB0 t]) (Finset.mem_range.mpr (by omega)))
      have hC2A_le : ∀ i ≤ j, C2A i ≤ C_op := fun i hi =>
        (by linarith [hCA0 i, hCB0 i] : C2A i ≤ CA i + C2A i + CB i).trans
          (Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun t => CA t + C2A t + CB t)
            (fun t _ => by linarith [hCA0 t, hC2A0 t, hCB0 t]) (Finset.mem_range.mpr (by omega)))
      have hCB_le : ∀ i ≤ j, CB i ≤ C_op := fun i hi =>
        (by linarith [hCA0 i, hC2A0 i] : CB i ≤ CA i + C2A i + CB i).trans
          (Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun t => CA t + C2A t + CB t)
            (fun t _ => by linarith [hCA0 t, hC2A0 t, hCB0 t]) (Finset.mem_range.mpr (by omega)))
      let C_new : ℝ := (2 : ℝ) ^ m * B_main + (1 + 5 * C_op) * C_prev
      refine ⟨C_new, by positivity, fun γ K hlen hγ hK => ?_⟩
      cases γ with
      | nil => simp at hlen
      | cons a l₀ =>
        have hlen' : l₀.length = m := by simpa using hlen
        have ha : 0 ≤ a ∧ a ≤ 1 := hγ a List.mem_cons_self
        have hl₀ : ∀ g ∈ l₀, 0 ≤ g ∧ g ≤ 1 := fun g hg => hγ g (List.mem_cons_of_mem _ hg)
        have hKpos : 0 < K := by linarith
        have hKC : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKpos.ne'
        have hKinv_le : ‖((K : ℂ)⁻¹)‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
          exact inv_le_one_of_one_le₀ hK
        have hK2inv_le : ‖(((K : ℂ) ^ 2)⁻¹)‖ ≤ 1 := by
          rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hK)
        obtain ⟨R, hRzero, hRbd, hReq⟩ := hprev l₀ K hlen' hl₀ hK
        let R' : ℕ → Polynomial ℂ := fun l =>
          if 2 * (m + 1) ≤ l then 0 else
          (if l % 2 = 0 then
            Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - l / 2) : ℂ)) * bochnerOpC A B₁ (A_C ^ (l / 2))
          else
            Polynomial.C (elemSymm l₀ (m - l / 2) : ℂ) *
              (2 * A_C * (A_C ^ (l / 2)).derivative + B_C * A_C ^ (l / 2))) +
          Polynomial.C (a : ℂ) * R l +
          Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l) +
          (if 1 ≤ l then
            Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1))
          else 0) +
          (if 2 ≤ l then
            A_C * R (l - 2)
          else 0)
        refine ⟨R', fun l hl => ite_eq_left hl, ?_, ?_⟩
        · -- Derivative bound for i ≤ j
          intro i hi l z hz
          dsimp only [R']
          by_cases hge : 2 * (m + 1) ≤ l
          · simp only [ite_eq_left hge, Function.iterate_fixed (derivative_zero (R := ℂ)), eval_zero, norm_zero]
            positivity
          · simp only [ite_eq_right hge]
            have hlt : l < 2 * (m + 1) := Nat.lt_of_not_ge hge
            have hdiv_le : l / 2 ≤ m := by omega
            have hsig_bd : ‖(elemSymm l₀ (m - l / 2) : ℂ)‖ ≤ (2 : ℝ) ^ m := by
              have hs := elemSymm_nonneg_le hl₀ (m - l / 2)
              rw [hlen'] at hs
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
              exact hs.2
            -- Term 1: main remainder
            have ht1 : ‖(Polynomial.derivative^[i]
                (if l % 2 = 0 then
                  Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - l / 2) : ℂ)) * bochnerOpC A B₁ (A_C ^ (l / 2))
                else
                  Polynomial.C (elemSymm l₀ (m - l / 2) : ℂ) *
                    (2 * A_C * (A_C ^ (l / 2)).derivative + B_C * A_C ^ (l / 2)))).eval z‖ ≤
                (2 : ℝ) ^ m * B_main := by
              have hM_le : M0 (l / 2) + M1 (l / 2) ≤ B_main :=
                Finset.single_le_sum (fun k _ => add_nonneg (hM0_0 k) (hM1_0 k))
                  (Finset.mem_range.mpr (by omega))
              split_ifs
              · rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul, norm_mul]
                have h1 : ‖((K : ℂ)⁻¹)‖ * ‖(elemSymm l₀ (m - l / 2) : ℂ)‖ ≤ (2 : ℝ) ^ m := by
                  calc _ ≤ 1 * (2 : ℝ) ^ m := mul_le_mul hKinv_le hsig_bd (norm_nonneg _) zero_le_one
                    _ = (2 : ℝ) ^ m := one_mul _
                have h2 : ‖(Polynomial.derivative^[i] (bochnerOpC A B₁ (A_C ^ (l / 2)))).eval z‖ ≤ B_main :=
                  (hM0 (l / 2) i hi z hz).trans (by linarith [hM1_0 (l / 2)])
                exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              · rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul]
                have h2 : ‖(Polynomial.derivative^[i] (2 * A_C * (A_C ^ (l / 2)).derivative + B_C * A_C ^ (l / 2))).eval z‖ ≤ B_main :=
                  (hM1 (l / 2) i hi z hz).trans (by linarith [hM0_0 (l / 2)])
                exact mul_le_mul hsig_bd h2 (norm_nonneg _) (by positivity)
            -- Term 2: a * R l
            have ht2 : ‖(Polynomial.derivative^[i] (Polynomial.C (a : ℂ) * R l)).eval z‖ ≤ C_prev := by
              rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
              calc a * ‖(Polynomial.derivative^[i] (R l)).eval z‖
                  ≤ 1 * C_prev := mul_le_mul ha.2 (hRbd i (by omega) l z hz) (norm_nonneg _) zero_le_one
                _ = C_prev := one_mul _
            -- Term 3: K⁻² * bochnerOpC (R l)
            have ht3 : ‖(Polynomial.derivative^[i] (Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l))).eval z‖ ≤
                2 * C_op * C_prev := by
              rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul]
              have hboch : ‖(Polynomial.derivative^[i] (bochnerOpC A B₁ (R l))).eval z‖ ≤ 2 * C_op * C_prev := by
                unfold bochnerOpC
                rw [poly_deriv_add, eval_add]
                have hA2 : ‖(Polynomial.derivative^[i] (A_C * (R l).derivative.derivative)).eval z‖ ≤ C_op * C_prev := by
                  have h' := hCA i (R l).derivative.derivative C_prev (fun t ht w hw => by
                    have hshift : Polynomial.derivative^[t] (R l).derivative.derivative =
                        Polynomial.derivative^[t + 2] (R l) := by
                      rw [Function.iterate_add_apply]; rfl
                    rw [hshift]; exact hRbd (t + 2) (by omega) l w hw) z hz
                  exact h'.trans (mul_le_mul_of_nonneg_right (hCA_le i hi) hC_prev0)
                have hB1 : ‖(Polynomial.derivative^[i] (B_C * (R l).derivative)).eval z‖ ≤ C_op * C_prev := by
                  have h' := hCB i (R l).derivative C_prev (fun t ht w hw => by
                    have hshift : Polynomial.derivative^[t] (R l).derivative =
                        Polynomial.derivative^[t + 1] (R l) := by
                      rw [Function.iterate_succ_apply]
                    rw [hshift]; exact hRbd (t + 1) (by omega) l w hw) z hz
                  exact h'.trans (mul_le_mul_of_nonneg_right (hCB_le i hi) hC_prev0)
                exact (norm_add_le _ _).trans (by linarith)
              calc ‖(((K : ℂ) ^ 2)⁻¹)‖ * ‖(Polynomial.derivative^[i] (bochnerOpC A B₁ (R l))).eval z‖
                  ≤ 1 * (2 * C_op * C_prev) := mul_le_mul hK2inv_le hboch (norm_nonneg _) zero_le_one
                _ = 2 * C_op * C_prev := one_mul _
            -- Term 4: K⁻¹ * (2 A_C (R (l-1))' + B_C R (l-1))
            have ht4 : ‖(Polynomial.derivative^[i] (if 1 ≤ l then
                Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1)) else 0)).eval z‖ ≤
                2 * C_op * C_prev := by
              split_ifs
              · rw [poly_deriv_C_mul, eval_mul, eval_C, norm_mul]
                have hmid : ‖(Polynomial.derivative^[i] (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1))).eval z‖ ≤
                    2 * C_op * C_prev := by
                  rw [poly_deriv_add, eval_add]
                  have h1 : ‖(Polynomial.derivative^[i] (2 * A_C * (R (l - 1)).derivative)).eval z‖ ≤ C_op * C_prev := by
                    have h' := hC2A i (R (l - 1)).derivative C_prev (fun t ht w hw => by
                      have hshift : Polynomial.derivative^[t] (R (l - 1)).derivative =
                          Polynomial.derivative^[t + 1] (R (l - 1)) := by
                        rw [Function.iterate_succ_apply]
                      rw [hshift]; exact hRbd (t + 1) (by omega) (l - 1) w hw) z hz
                    exact h'.trans (mul_le_mul_of_nonneg_right (hC2A_le i hi) hC_prev0)
                  have h2 : ‖(Polynomial.derivative^[i] (B_C * R (l - 1))).eval z‖ ≤ C_op * C_prev := by
                    have h' := hCB i (R (l - 1)) C_prev (fun t ht w hw => hRbd t (by omega) (l - 1) w hw) z hz
                    exact h'.trans (mul_le_mul_of_nonneg_right (hCB_le i hi) hC_prev0)
                  exact (norm_add_le _ _).trans (by linarith)
                calc ‖((K : ℂ)⁻¹)‖ * _ ≤ 1 * (2 * C_op * C_prev) :=
                      mul_le_mul hKinv_le hmid (norm_nonneg _) zero_le_one
                  _ = 2 * C_op * C_prev := one_mul _
              · simp only [Function.iterate_fixed (derivative_zero (R := ℂ)), eval_zero, norm_zero]
                positivity
            -- Term 5: A_C * R (l - 2)
            have ht5 : ‖(Polynomial.derivative^[i] (if 2 ≤ l then A_C * R (l - 2) else 0)).eval z‖ ≤
                C_op * C_prev := by
              split_ifs
              · have h' := hCA i (R (l - 2)) C_prev (fun t ht w hw => hRbd t (by omega) (l - 2) w hw) z hz
                exact h'.trans (mul_le_mul_of_nonneg_right (hCA_le i hi) hC_prev0)
              · simp only [Function.iterate_fixed (derivative_zero (R := ℂ)), eval_zero, norm_zero]
                positivity
            -- Sum all 5 bounds
            simp only [poly_deriv_add, eval_add]
            have hnorm5 : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e => by
              have h1 := norm_add_le (a + b + c + d) e
              have h2 := norm_add_le (a + b + c) d
              have h3 := norm_add_le (a + b) c
              have h4 := norm_add_le a b
              linarith
            refine (hnorm5 _ _ _ _ _).trans ?_
            dsimp only [C_new]
            linarith
        · -- Algebraic operator identity for all p : Polynomial ℂ
          intro p
          simp only [List.map_cons, applyPolyOp, hReq p, bochnerOpC_add, bochnerOpC_sum,
            bochnerOpC_C_mul, mul_add]
          conv_lhs => simp only [Finset.mul_sum]
          -- Expand bochnerOpC on the main sum and remainder sum using bochnerOpC_mul_iterDeriv
          have hmain_step :
              (∑ k ∈ Finset.range (m + 1),
                Polynomial.C (a : ℂ) * (Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                  A_C ^ k * Polynomial.derivative^[2 * k] p)) +
              (∑ k ∈ Finset.range (m + 1),
                Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁
                  (Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                    A_C ^ k * Polynomial.derivative^[2 * k] p)) =
              (∑ k ∈ Finset.range (m + 1 + 1),
                Polynomial.C ((elemSymm (a :: l₀) (m + 1 - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                  A_C ^ k * Polynomial.derivative^[2 * k] p) +
              Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (if l % 2 = 0 then
                    Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - l / 2) : ℂ)) * bochnerOpC A B₁ (A_C ^ (l / 2))
                  else
                    Polynomial.C (elemSymm l₀ (m - l / 2) : ℂ) *
                      (2 * A_C * (A_C ^ (l / 2)).derivative + B_C * A_C ^ (l / 2))) *
                  Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p := by
            -- First split the second sum on LHS into top (2k+2) + lower (2k and 2k+1)
            have hTmain :
                ∑ k ∈ Finset.range (m + 1),
                  Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁
                    (Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                      A_C ^ k * Polynomial.derivative^[2 * k] p) =
                (∑ k ∈ Finset.range (m + 1),
                  Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * (k + 1)))⁻¹) *
                    A_C ^ (k + 1) * Polynomial.derivative^[2 * (k + 1)] p) +
                Polynomial.C ((K : ℂ)⁻¹) *
                  ∑ k ∈ Finset.range (m + 1),
                    (Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - k) : ℂ)) * bochnerOpC A B₁ (A_C ^ k) *
                      Polynomial.C (((K : ℂ) ^ (2 * k))⁻¹) * Polynomial.derivative^[2 * k] p +
                     Polynomial.C (elemSymm l₀ (m - k) : ℂ) * (2 * A_C * (A_C ^ k).derivative + B_C * A_C ^ k) *
                      Polynomial.C (((K : ℂ) ^ (2 * k + 1))⁻¹) * Polynomial.derivative^[2 * k + 1] p) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_assoc, bochnerOpC_C_mul, bochnerOpC_mul_iterDeriv]
              have hK1 : (((K : ℂ) ^ 2)⁻¹) * (((K : ℂ) ^ (2 * k))⁻¹) = ((K : ℂ) ^ (2 * (k + 1)))⁻¹ := by
                rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, mul_inv]; ring
              have hK2 : (((K : ℂ) ^ 2)⁻¹) * (((K : ℂ) ^ (2 * k))⁻¹) =
                  ((K : ℂ)⁻¹) * ((K : ℂ) ^ (2 * k + 1))⁻¹ := by
                rw [sq, pow_succ (K : ℂ) (2 * k), mul_inv, mul_inv]; ring
              have hK3 : (((K : ℂ) ^ 2)⁻¹) * (((K : ℂ) ^ (2 * k))⁻¹) =
                  ((K : ℂ)⁻¹) * (((K : ℂ)⁻¹) * ((K : ℂ) ^ (2 * k))⁻¹) := by
                rw [sq, mul_inv]; ring
              have hA1 : A_C * A_C ^ k = A_C ^ (k + 1) := by rw [pow_succ']
              have h2k2 : 2 * k + 2 = 2 * (k + 1) := by omega
              dsimp only [A_C, B_C]
              rw [h2k2, ← hA1]
              simp only [map_mul]
              have hC1 : Polynomial.C (((K : ℂ) ^ 2)⁻¹) * Polynomial.C (((K : ℂ) ^ (2 * k))⁻¹) =
                  Polynomial.C (((K : ℂ) ^ (2 * (k + 1)))⁻¹) := by rw [← map_mul, hK1]
              have hC2 : Polynomial.C (((K : ℂ) ^ 2)⁻¹) * Polynomial.C (((K : ℂ) ^ (2 * k))⁻¹) =
                  Polynomial.C ((K : ℂ)⁻¹) * Polynomial.C (((K : ℂ) ^ (2 * k + 1))⁻¹) := by rw [← map_mul, hK2, map_mul]
              have hC3 : Polynomial.C (((K : ℂ) ^ 2)⁻¹) * Polynomial.C (((K : ℂ) ^ (2 * k))⁻¹) =
                  Polynomial.C ((K : ℂ)⁻¹) * (Polynomial.C ((K : ℂ)⁻¹) * Polynomial.C (((K : ℂ) ^ (2 * k))⁻¹)) := by
                rw [← map_mul, hK3, map_mul, map_mul]
              linear_combination
                (Polynomial.C (elemSymm l₀ (m - k) : ℂ) * (A_C * A_C ^ k) * Polynomial.derivative^[2 * (k + 1)] p) * hC1 +
                (Polynomial.C (elemSymm l₀ (m - k) : ℂ) * (2 * A_C * (A_C ^ k).derivative + B_C * A_C ^ k) * Polynomial.derivative^[2 * k + 1] p) * hC2 +
                (Polynomial.C (elemSymm l₀ (m - k) : ℂ) * bochnerOpC A B₁ (A_C ^ k) * Polynomial.derivative^[2 * k] p) * hC3
            rw [hTmain]
            -- Match the two halves: leading sum via elemSymm, remainder sum via sum_range_two_mul
            have hlead :
                (∑ k ∈ Finset.range (m + 1),
                  Polynomial.C (a : ℂ) * (Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                    A_C ^ k * Polynomial.derivative^[2 * k] p)) +
                (∑ k ∈ Finset.range (m + 1),
                  Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * (k + 1)))⁻¹) *
                    A_C ^ (k + 1) * Polynomial.derivative^[2 * (k + 1)] p) =
                ∑ k ∈ Finset.range (m + 1 + 1),
                  Polynomial.C ((elemSymm (a :: l₀) (m + 1 - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
                    A_C ^ k * Polynomial.derivative^[2 * k] p := by
              conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
              conv_lhs => arg 1; rw [Finset.sum_range_succ']
              conv_lhs => arg 2; rw [Finset.sum_range_succ]
              have htop : elemSymm (a :: l₀) (m + 1 - (m + 1)) = elemSymm l₀ (m - m) := by
                simp [elemSymm_zero]
              have hbot : elemSymm (a :: l₀) (m + 1 - 0) = a * elemSymm l₀ m := by
                have hgt : elemSymm l₀ (m + 1) = 0 := elemSymm_eq_zero_of_gt l₀ (by omega)
                simp [elemSymm, hgt]
              have hmid :
                  (∑ k ∈ Finset.range m,
                    Polynomial.C (a : ℂ) * (Polynomial.C ((elemSymm l₀ (m - (k + 1)) : ℂ) * ((K : ℂ) ^ (2 * (k + 1)))⁻¹) *
                      A_C ^ (k + 1) * Polynomial.derivative^[2 * (k + 1)] p)) +
                  (∑ k ∈ Finset.range m,
                    Polynomial.C ((elemSymm l₀ (m - k) : ℂ) * ((K : ℂ) ^ (2 * (k + 1)))⁻¹) *
                      A_C ^ (k + 1) * Polynomial.derivative^[2 * (k + 1)] p) =
                  ∑ k ∈ Finset.range m,
                    Polynomial.C ((elemSymm (a :: l₀) (m + 1 - (k + 1)) : ℂ) * ((K : ℂ) ^ (2 * (k + 1)))⁻¹) *
                      A_C ^ (k + 1) * Polynomial.derivative^[2 * (k + 1)] p := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkm : k < m := Finset.mem_range.mp hk
                have hrec : elemSymm (a :: l₀) (m + 1 - (k + 1)) =
                    elemSymm l₀ (m - k) + a * elemSymm l₀ (m - (k + 1)) := by
                  have hsub1 : m + 1 - (k + 1) = m - k := by omega
                  have hge1 : 1 ≤ m - k := by omega
                  have hsub2 : m - k - 1 = m - (k + 1) := by omega
                  rw [hsub1, elemSymm_cons]; simp [hge1, hsub2]
                rw [hrec]
                simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
                ring
              rw [htop, hbot]
              have hbot_term : Polynomial.C (a : ℂ) *
                  (Polynomial.C ((elemSymm l₀ (m - 0) : ℂ) * ((K : ℂ) ^ (2 * 0))⁻¹) * A_C ^ 0 *
                    Polynomial.derivative^[2 * 0] p) =
                  Polynomial.C (((a * elemSymm l₀ m : ℝ) : ℂ) * ((K : ℂ) ^ (2 * 0))⁻¹) * A_C ^ 0 *
                    Polynomial.derivative^[2 * 0] p := by
                simp only [Nat.sub_zero, Complex.ofReal_mul, map_mul]; ring
              rw [hbot_term]
              linear_combination hmid
            have hrem_even_odd :
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (if l % 2 = 0 then
                    Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - l / 2) : ℂ)) * bochnerOpC A B₁ (A_C ^ (l / 2))
                  else
                    Polynomial.C (elemSymm l₀ (m - l / 2) : ℂ) *
                      (2 * A_C * (A_C ^ (l / 2)).derivative + B_C * A_C ^ (l / 2))) *
                  Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p =
                ∑ k ∈ Finset.range (m + 1),
                  (Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - k) : ℂ)) * bochnerOpC A B₁ (A_C ^ k) *
                    Polynomial.C (((K : ℂ) ^ (2 * k))⁻¹) * Polynomial.derivative^[2 * k] p +
                   Polynomial.C (elemSymm l₀ (m - k) : ℂ) * (2 * A_C * (A_C ^ k).derivative + B_C * A_C ^ k) *
                    Polynomial.C (((K : ℂ) ^ (2 * k + 1))⁻¹) * Polynomial.derivative^[2 * k + 1] p) := by
              rw [sum_range_two_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hev : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
              have hdiv1 : (2 * k) / 2 = k := by omega
              have hdiv2 : (2 * k + 1) / 2 = k := by omega
              simp [hev, hdiv1, hdiv2]
            rw [hrem_even_odd]
            linear_combination hlead
          -- Now expand the operator on the previous remainder sum
          have hrem_step :
              (Polynomial.C (a : ℂ) * (Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * m), R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p)) +
              (Polynomial.C (((K : ℂ) ^ 2)⁻¹) * (Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * m),
                  bochnerOpC A B₁ (R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p))) =
              Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (Polynomial.C (a : ℂ) * R l +
                   Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l) +
                   (if 1 ≤ l then
                     Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1)) else 0) +
                   (if 2 ≤ l then A_C * R (l - 2) else 0)) *
                  Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p := by
            have hT_R : ∀ l : ℕ,
                bochnerOpC A B₁ (R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p) =
                (bochnerOpC A B₁ (R l) * Polynomial.derivative^[l] p +
                 (2 * A_C * (R l).derivative + B_C * R l) * Polynomial.derivative^[l + 1] p +
                 (A_C * R l) * Polynomial.derivative^[l + 2] p) * Polynomial.C (((K : ℂ) ^ l)⁻¹) := by
              intro l
              rw [show R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p =
                  Polynomial.C (((K : ℂ) ^ l)⁻¹) * (R l * Polynomial.derivative^[l] p) by ring,
                bochnerOpC_C_mul, bochnerOpC_mul_iterDeriv]
              dsimp only [A_C, B_C]; ring
            simp_rw [hT_R]
            -- Factor out C(K⁻¹) from LHS
            rw [show Polynomial.C (a : ℂ) * (Polynomial.C ((K : ℂ)⁻¹) *
                  ∑ l ∈ Finset.range (2 * m), R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p) +
                Polynomial.C (((K : ℂ) ^ 2)⁻¹) * (Polynomial.C ((K : ℂ)⁻¹) *
                  ∑ l ∈ Finset.range (2 * m),
                    (bochnerOpC A B₁ (R l) * Polynomial.derivative^[l] p +
                     (2 * A_C * (R l).derivative + B_C * R l) * Polynomial.derivative^[l + 1] p +
                     (A_C * R l) * Polynomial.derivative^[l + 2] p) * Polynomial.C (((K : ℂ) ^ l)⁻¹)) =
                Polynomial.C ((K : ℂ)⁻¹) *
                  ((∑ l ∈ Finset.range (2 * m),
                    (Polynomial.C (a : ℂ) * R l + Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l)) *
                      Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p) +
                   (∑ l ∈ Finset.range (2 * m),
                    Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R l).derivative + B_C * R l) *
                      Polynomial.C (((K : ℂ) ^ (l + 1))⁻¹) * Polynomial.derivative^[l + 1] p) +
                   (∑ l ∈ Finset.range (2 * m),
                    (A_C * R l) * Polynomial.C (((K : ℂ) ^ (l + 2))⁻¹) * Polynomial.derivative^[l + 2] p)) by
              rw [mul_left_comm (Polynomial.C (a : ℂ)), mul_left_comm (Polynomial.C (((K : ℂ) ^ 2)⁻¹)), ← mul_add]
              congr 1
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              have hK1 : Polynomial.C (((K : ℂ) ^ 2)⁻¹) * Polynomial.C (((K : ℂ) ^ l)⁻¹) =
                  Polynomial.C ((K : ℂ)⁻¹) * Polynomial.C (((K : ℂ) ^ (l + 1))⁻¹) := by
                rw [← map_mul, ← map_mul, sq, pow_succ, mul_inv, mul_inv]; congr 1; ring
              have hK2 : Polynomial.C (((K : ℂ) ^ 2)⁻¹) * Polynomial.C (((K : ℂ) ^ l)⁻¹) =
                  Polynomial.C (((K : ℂ) ^ (l + 2))⁻¹) := by
                rw [← map_mul, pow_add, mul_inv]; congr 1; ring
              linear_combination
                ((2 * A_C * (R l).derivative + B_C * R l) * Polynomial.derivative^[l + 1] p) * hK1 +
                ((A_C * R l) * Polynomial.derivative^[l + 2] p) * hK2]
            congr 1
            -- Now reindex the 3 sums into range (2 * (m + 1)) using R l = 0 for l ≥ 2 * m
            have hs0 :
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (Polynomial.C (a : ℂ) * R l + Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l)) *
                    Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p =
                ∑ l ∈ Finset.range (2 * m),
                  (Polynomial.C (a : ℂ) * R l + Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l)) *
                    Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p := by
              rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
              simp [hRzero (2 * m) (by omega), hRzero (2 * m + 1) (by omega), bochnerOpC_zero]
            have hs1 :
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (if 1 ≤ l then
                    Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1)) else 0) *
                    Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p =
                ∑ l ∈ Finset.range (2 * m),
                  Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R l).derivative + B_C * R l) *
                    Polynomial.C (((K : ℂ) ^ (l + 1))⁻¹) * Polynomial.derivative^[l + 1] p := by
              rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
              have hlast : R (2 * m + 1 - 1) = 0 := hRzero _ (by omega)
              simp only [show ¬ 1 ≤ 0 by omega, show 1 ≤ 2 * m + 1 by omega, ↓reduceIte, hlast,
                derivative_zero, mul_zero, add_zero, zero_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              have hl1 : 1 ≤ l + 1 := Nat.succ_pos l
              simp [hl1]
            have hs2 :
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (if 2 ≤ l then A_C * R (l - 2) else 0) *
                    Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p =
                ∑ l ∈ Finset.range (2 * m),
                  (A_C * R l) * Polynomial.C (((K : ℂ) ^ (l + 2))⁻¹) * Polynomial.derivative^[l + 2] p := by
              rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte, zero_mul, add_zero]
              refine Finset.sum_congr rfl fun l _ => ?_
              have hl2 : 2 ≤ l + 1 + 1 := by omega
              have hsub : l + 1 + 1 - 2 = l := by omega
              simp [hl2, hsub]
            rw [← hs0, ← hs1, ← hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
          -- Combine hmain_step and hrem_step!
          have hR'_sum :
              ∑ l ∈ Finset.range (2 * (m + 1)),
                R' l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p =
              (∑ l ∈ Finset.range (2 * (m + 1)),
                (if l % 2 = 0 then
                  Polynomial.C (((K : ℂ)⁻¹) * (elemSymm l₀ (m - l / 2) : ℂ)) * bochnerOpC A B₁ (A_C ^ (l / 2))
                else
                  Polynomial.C (elemSymm l₀ (m - l / 2) : ℂ) *
                    (2 * A_C * (A_C ^ (l / 2)).derivative + B_C * A_C ^ (l / 2))) *
                Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p) +
              (∑ l ∈ Finset.range (2 * (m + 1)),
                (Polynomial.C (a : ℂ) * R l +
                 Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l) +
                 (if 1 ≤ l then
                   Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1)) else 0) +
                 (if 2 ≤ l then A_C * R (l - 2) else 0)) *
                Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlt : ¬ 2 * (m + 1) ≤ l := Nat.not_le_of_lt (Finset.mem_range.mp hl)
            dsimp only [R']; rw [ite_eq_right hlt]; ring
          rw [show 2 * m + 2 * 1 = 2 * (m + 1) by omega, hR'_sum, mul_add]
          have hrem_step' :
              (∑ l ∈ Finset.range (2 * m),
                Polynomial.C (a : ℂ) * (Polynomial.C ((K : ℂ)⁻¹) *
                  (R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p))) +
              (∑ l ∈ Finset.range (2 * m),
                Polynomial.C (((K : ℂ) ^ 2)⁻¹) * (Polynomial.C ((K : ℂ)⁻¹) *
                  bochnerOpC A B₁ (R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p))) =
              Polynomial.C ((K : ℂ)⁻¹) *
                ∑ l ∈ Finset.range (2 * (m + 1)),
                  (Polynomial.C (a : ℂ) * R l +
                   Polynomial.C (((K : ℂ) ^ 2)⁻¹) * bochnerOpC A B₁ (R l) +
                   (if 1 ≤ l then
                     Polynomial.C ((K : ℂ)⁻¹) * (2 * A_C * (R (l - 1)).derivative + B_C * R (l - 1)) else 0) +
                   (if 2 ≤ l then A_C * R (l - 2) else 0)) *
                  Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] p := by
            simp only [← Finset.mul_sum]; exact hrem_step
          linear_combination hmain_step + hrem_step'
  obtain ⟨C, hC0, hC⟩ := hstrong M 0
  refine ⟨C, hC0, fun γ K hlen hγ hK => ?_⟩
  obtain ⟨R, _, hRb, hReq⟩ := hC γ K hlen hγ hK
  exact ⟨R, fun l _ z hz => by simpa using hRb 0 le_rfl l z hz, hReq⟩

/-! ### 3. Jet nonvanishing, Grönwall exponential upper bound, and Cauchy lower bound -/

/-- If a nonzero polynomial `f : Polynomial ℂ` satisfies `A_C ^ M * f^{(b)} + ∑_{k<b} C_k * f^{(k)} = 0`
and `A_C(x₀) ≠ 0`, then at least one derivative `f^{(j)}(x₀)` (`j < b`) is nonzero. -/
theorem jet_ne_zero_of_ode {b : ℕ} {A_pow : Polynomial ℂ} {C_coeff : ℕ → Polynomial ℂ}
    {f : Polynomial ℂ} {x₀ : ℂ} (hf : f ≠ 0) (hA0 : A_pow.eval x₀ ≠ 0)
    (hode : A_pow * (Polynomial.derivative^[b] f) +
        ∑ k ∈ Finset.range b, C_coeff k * (Polynomial.derivative^[k] f) = 0) :
    ∃ j : Fin b, (Polynomial.derivative^[j.val] f).eval x₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  -- Prove by strong induction on n that (derivative^[n] f).eval x₀ = 0 for ALL n : ℕ
  have hall_n : ∀ n : ℕ, (Polynomial.derivative^[n] f).eval x₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hnb : n < b
      · exact hall ⟨n, hnb⟩
      · -- Write n = b + m and differentiate hode m times at x₀ using Leibniz rule!
        let m : ℕ := n - b
        have hnm : n = b + m := by omega
        -- Differentiate hode m times
        have hdiff_m := congrArg (fun p : Polynomial ℂ => (Polynomial.derivative^[m] p).eval x₀) hode
        have hiter_add : ∀ (P R : Polynomial ℂ),
            Polynomial.derivative^[m] (P + R) = Polynomial.derivative^[m] P + Polynomial.derivative^[m] R :=
          poly_deriv_add m
        have hiter_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℂ),
            Polynomial.derivative^[m] (∑ i ∈ s, g i) = ∑ i ∈ s, Polynomial.derivative^[m] (g i) := by
          intro s g; classical
          induction s using Finset.induction_on with
          | empty => simp [Function.iterate_fixed (derivative_zero (R := ℂ))]
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, hiter_add, ihs]
        simp only [Function.iterate_fixed (derivative_zero (R := ℂ)), eval_zero] at hdiff_m
        rw [hiter_add, hiter_sum (Finset.range b), eval_add] at hdiff_m
        change _ + (Polynomial.evalRingHom x₀) (∑ k ∈ Finset.range b, _) = 0 at hdiff_m
        rw [map_sum] at hdiff_m
        -- Every term in the sum over k < b vanishes at x₀ by ih!
        have hsum_zero :
            ∑ k ∈ Finset.range b, (Polynomial.evalRingHom x₀) (Polynomial.derivative^[m] (C_coeff k * Polynomial.derivative^[k] f)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkb : k < b := Finset.mem_range.mp hk
          rw [poly_deriv_leibniz m (C_coeff k) (Polynomial.derivative^[k] f), map_sum]
          apply Finset.sum_eq_zero
          intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          change (Polynomial.C (Nat.choose m i : ℂ) *
            (Polynomial.derivative^[m - i] (C_coeff k) * Polynomial.derivative^[i] (Polynomial.derivative^[k] f))).eval x₀ = 0
          rw [eval_mul, eval_mul, ← Function.iterate_add_apply]
          have hlt : i + k < n := by omega
          rw [ih (i + k) hlt, mul_zero, mul_zero]
        -- In A_pow * f^{(b)}, all terms with i < m vanish by ih, leaving A_pow(x₀) * f^{(n)}(x₀) = 0!
        have hlead : (Polynomial.derivative^[m] (A_pow * Polynomial.derivative^[b] f)).eval x₀ =
            A_pow.eval x₀ * (Polynomial.derivative^[n] f).eval x₀ := by
          rw [poly_deriv_leibniz m A_pow (Polynomial.derivative^[b] f)]
          change (Polynomial.evalRingHom x₀) (∑ i ∈ Finset.range (m + 1), _) = _
          rw [map_sum, Finset.sum_range_succ]
          have hlow : ∑ i ∈ Finset.range m,
              (Polynomial.evalRingHom x₀) (Polynomial.C (Nat.choose m i : ℂ) *
                (Polynomial.derivative^[m - i] A_pow *
                  Polynomial.derivative^[i] (Polynomial.derivative^[b] f))) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have him : i < m := Finset.mem_range.mp hi
            change (Polynomial.C (Nat.choose m i : ℂ) *
              (Polynomial.derivative^[m - i] A_pow *
                Polynomial.derivative^[i] (Polynomial.derivative^[b] f))).eval x₀ = 0
            rw [eval_mul, eval_mul, ← Function.iterate_add_apply]
            have hlt : i + b < n := by omega
            rw [ih (i + b) hlt, mul_zero, mul_zero]
          rw [hlow, zero_add]
          change (Polynomial.C (Nat.choose m m : ℂ) *
            (Polynomial.derivative^[m - m] A_pow * Polynomial.derivative^[m] (Polynomial.derivative^[b] f))).eval x₀ = _
          rw [Nat.choose_self, Nat.sub_self]
          simp only [Nat.cast_one, map_one, one_mul, Function.iterate_zero, id_eq, eval_mul,
            ← Function.iterate_add_apply]
          rw [show m + b = n by omega]
        rw [hlead, hsum_zero, add_zero] at hdiff_m
        exact (mul_eq_zero.mp hdiff_m).resolve_left hA0
  -- A polynomial whose derivatives all vanish at x₀ is zero (Taylor expansion)!
  have hf_zero : f = 0 := by
    have hcomp : f.comp (Polynomial.X + Polynomial.C x₀) = 0 := by
      ext k
      -- coeff k of f(X + x₀) = (derivative^[k] f).eval x₀ / k!
      have htaylor : (f.comp (Polynomial.X + Polynomial.C x₀)).coeff k * (Nat.factorial k : ℂ) =
          (Polynomial.derivative^[k] f).eval x₀ := by
        have hderiv_comp : ∀ j : ℕ,
            Polynomial.derivative^[j] (f.comp (Polynomial.X + Polynomial.C x₀)) =
              (Polynomial.derivative^[j] f).comp (Polynomial.X + Polynomial.C x₀) := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Function.iterate_succ_apply', ihj, derivative_comp, derivative_add, derivative_X,
              derivative_C, add_zero, one_mul, Function.iterate_succ_apply']
        have hev0 := congrArg (Polynomial.eval 0) (hderiv_comp k)
        simp only [eval_comp, eval_add, eval_X, eval_C, zero_add] at hev0
        rw [← hev0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
        simp [Nat.descFactorial_self]; ring
      rw [hall_n k] at htaylor
      have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact (mul_eq_zero.mp htaylor).resolve_right hfac
    have hback := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C x₀)) hcomp
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at hback
    exact hback
  exact hf hf_zero

/-- **Elementary Grönwall lemma along any C¹ curve `γ : ℝ → ℂ`:**
If `Y : ℝ → Fin b → ℂ` satisfies `‖Y'(t)‖ ≤ α * ‖Y(t)‖` (in Euclidean norm `∑_j ‖Y_j‖²`) on `[0, T]`,
then `∑_j ‖Y_j(T)‖² ≤ exp(2 α T) * ∑_j ‖Y_j(0)‖²`. -/
lemma gronwall_sum_sq {b : ℕ} {Y Y' : ℝ → Fin b → ℂ} {α T : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin b, HasDerivAt (fun s => Y s j) (Y' t j) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ j : Fin b, ‖Y' t j‖ ^ 2 ≤ α ^ 2 * ∑ j : Fin b, ‖Y t j‖ ^ 2)
    (hα : 0 ≤ α) :
    ∑ j : Fin b, ‖Y T j‖ ^ 2 ≤ Real.exp (2 * α * T) * ∑ j : Fin b, ‖Y 0 j‖ ^ 2 := by
  let Φ : ℝ → ℝ := fun t => ∑ j : Fin b, ‖Y t j‖ ^ 2
  have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt Φ (∑ j : Fin b, 2 * (Y t j * starRingEnd ℂ (Y' t j)).re) t := by
    intro t ht
    have hterm : ∀ j : Fin b, HasDerivAt (fun s => ‖Y s j‖ ^ 2)
        (2 * (Y t j * starRingEnd ℂ (Y' t j)).re) t := by
      intro j
      have hre : HasDerivAt (fun s => (Y s j).re) (Y' t j).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht j)
      have him : HasDerivAt (fun s => (Y s j).im) (Y' t j).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht j)
      have hsq : (fun s => ‖Y s j‖ ^ 2) = fun s => (Y s j).re ^ 2 + (Y s j).im ^ 2 := by
        ext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      have hd := (hre.pow 2).add (him.pow 2)
      convert hd using 1
      simp [Complex.mul_re]
      ring
    exact HasDerivAt.fun_sum fun j _ => hterm j
  have hΦ_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ j : Fin b, 2 * (Y t j * starRingEnd ℂ (Y' t j)).re ≤ 2 * α * Φ t := by
    intro t ht
    by_cases hα0 : α = 0
    · subst hα0
      have h0 := hbound t ht
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h0
      have hY'0 : ∀ j : Fin b, Y' t j = 0 := by
        intro j
        have hle : ‖Y' t j‖ ^ 2 ≤ 0 := by
          have := Finset.single_le_sum (f := fun i : Fin b => ‖Y' t i‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j)
          linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      simp [hY'0]
    · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      -- Pointwise AM-GM: 2 * Re(y * conj y') ≤ 2 * ‖y‖ * ‖y'‖ ≤ α * ‖y‖² + α⁻¹ * ‖y'‖²
      calc ∑ j : Fin b, 2 * (Y t j * starRingEnd ℂ (Y' t j)).re
          ≤ ∑ j : Fin b, (α * ‖Y t j‖ ^ 2 + α⁻¹ * ‖Y' t j‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hre_le : (Y t j * starRingEnd ℂ (Y' t j)).re ≤ ‖Y t j‖ * ‖Y' t j‖ := by
              calc _ ≤ ‖Y t j * starRingEnd ℂ (Y' t j)‖ := Complex.re_le_norm _
                _ = ‖Y t j‖ * ‖Y' t j‖ := by rw [norm_mul, Complex.norm_conj]
            have hamgm : 2 * (‖Y t j‖ * ‖Y' t j‖) ≤ α * ‖Y t j‖ ^ 2 + α⁻¹ * ‖Y' t j‖ ^ 2 := by
              have hsq : 0 ≤ (Real.sqrt α * ‖Y t j‖ - (Real.sqrt α)⁻¹ * ‖Y' t j‖) ^ 2 := sq_nonneg _
              have h1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα
              have h2 : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, h1]
              have h3 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
                mul_inv_cancel₀ (Real.sqrt_pos.mpr hαpos).ne'
              have hexp : (Real.sqrt α * ‖Y t j‖ - (Real.sqrt α)⁻¹ * ‖Y' t j‖) ^ 2 =
                  (Real.sqrt α) ^ 2 * ‖Y t j‖ ^ 2 - 2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖Y t j‖ * ‖Y' t j‖) +
                  ((Real.sqrt α)⁻¹) ^ 2 * ‖Y' t j‖ ^ 2 := by ring
              rw [h1, h2, h3] at hexp
              linarith
            linarith
        _ = α * (∑ j : Fin b, ‖Y t j‖ ^ 2) + α⁻¹ * (∑ j : Fin b, ‖Y' t j‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ α * (∑ j : Fin b, ‖Y t j‖ ^ 2) + α⁻¹ * (α ^ 2 * ∑ j : Fin b, ‖Y t j‖ ^ 2) := by
            gcongr; exact hbound t ht
        _ = 2 * α * Φ t := by
            dsimp only [Φ]
            field_simp [hαpos.ne']
            ring
  let G : ℝ → ℝ := fun t => Real.exp (-(2 * α * t)) * Φ t
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt G (Real.exp (-(2 * α * t)) *
        ((∑ j : Fin b, 2 * (Y t j * starRingEnd ℂ (Y' t j)).re) - 2 * α * Φ t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(2 * α * s)))
        (Real.exp (-(2 * α * t)) * (-(2 * α))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(2 * α * s)) (-(2 * α)) t := by
        have h' := (hasDerivAt_id t).const_mul (-(2 * α))
        convert h' using 1
        · ext s; simp only [id_eq]; ring
        · ring
      exact h1.exp
    convert hexp.mul (hΦ_deriv t ht) using 1
    ring
  have hG_anti : AntitoneOn G (Set.Icc (0 : ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) T := interior_subset ht
      rw [(hG_deriv t htI).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hΦ_le t htI])
  have hGT := hG_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hG0 : G 0 = Φ 0 := by simp [G]
  rw [hG0] at hGT
  have hmul := mul_le_mul_of_nonneg_left hGT (Real.exp_pos (2 * α * T)).le
  dsimp only [G] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- **Ray-plus-circle Grönwall exponential upper bound (Equation (2.4)):**
If `x₀` and the circle `sphere x₀ ρ` avoid the zeros of `A`, then there exists `C_ρ ≥ 0`
(independent of `γ ∈ [0,1]^M`, `K ≥ 1`, and `f`) such that every polynomial `f` killed by
`∏_{g ∈ γ} (g I + K⁻² T)` with normalized `(2M)`-jet `‖f^{(j)}(x₀)‖ ≤ K^j` (`j < 2M`) satisfies
`‖f(z)‖ ≤ exp(C_ρ * K)` on the entire closed disk `closedBall x₀ ρ` (even if zeros of `A` lie
inside `ball x₀ ρ`, via maximum modulus). -/
theorem exp_upper_of_annihilator (A B₁ : Polynomial ℝ) (M : ℕ) (hM : 1 ≤ M)
    {x₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hAx0 : (A.map (algebraMap ℝ ℂ)).eval x₀ ≠ 0)
    (hAsph : ∀ z ∈ sphere x₀ ρ, (A.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    ∃ C_ρ : ℝ, 0 ≤ C_ρ ∧
      ∀ (γ : List ℝ) (K : ℝ) (f : Polynomial ℂ),
        γ.length = M → (∀ g ∈ γ, 0 ≤ g ∧ g ≤ 1) → 1 ≤ K →
        applyPolyOp A B₁ (List.map (fun g : ℝ => ((g : ℂ), ((K : ℂ) ^ 2)⁻¹)) γ) f = 0 →
        (∀ j < 2 * M, ‖(Polynomial.derivative^[j] f).eval x₀‖ ≤ K ^ j) →
        ∀ z ∈ closedBall x₀ ρ, ‖f.eval z‖ ≤ Real.exp (C_ρ * K) := by
  classical
  let A_C : Polynomial ℂ := A.map (algebraMap ℝ ℂ)
  have hAC_ne : A_C ≠ 0 := fun h => hAx0 (by simp [A_C, h])
  -- Step 1: Pick a ray angle θ₀ ∈ (-π, π) avoiding all roots of A_C
  let bad : Finset ℝ := A_C.roots.toFinset.image (fun w => Complex.arg (w - x₀))
  have hIoo_inf : (Set.Ioo (-Real.pi) Real.pi).Infinite :=
    Set.Ioo_infinite (by linarith [Real.pi_pos])
  obtain ⟨θ₀, hθ₀_mem, hθ₀_not_bad⟩ := hIoo_inf.exists_notMem_finset bad
  let ray : ℝ → ℂ := fun t => x₀ + (t : ℂ) * ((ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
  have hray_cont : Continuous ray := by fun_prop
  have hray_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, A_C.eval (ray t) ≠ 0 := by
    intro t ht hev
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp only [ray, Complex.ofReal_zero, zero_mul, add_zero] at hev
      exact hAx0 hev
    · have hmem_roots : ray t ∈ A_C.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hAC_ne]
        exact hev
      have harg : Complex.arg (ray t - x₀) = θ₀ := by
        have hsub : ray t - x₀ = (((t * ρ : ℝ) : ℂ)) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          dsimp only [ray]; push_cast; ring
        rw [hsub, Complex.arg_ofReal_mul (mul_pos htpos hρ), Complex.exp_mul_I,
          Complex.arg_cos_add_sin_mul_I ⟨hθ₀_mem.1, hθ₀_mem.2.le⟩]
      apply hθ₀_not_bad
      exact Finset.mem_image.mpr ⟨ray t, hmem_roots, harg⟩
  -- Step 2: Compact set Q = ray([0,1]) ∪ sphere x₀ ρ where A_C ≠ 0
  let Q : Set ℂ := (ray '' Set.Icc (0 : ℝ) 1) ∪ sphere x₀ ρ
  have hQ_comp : IsCompact Q := (isCompact_Icc.image hray_cont).union (isCompact_sphere x₀ ρ)
  have hQ_ne : ∀ z ∈ Q, (A_C ^ M).eval z ≠ 0 := by
    intro z hz
    rw [eval_pow]
    refine pow_ne_zero M ?_
    rcases hz with ⟨t, ht, rfl⟩ | hsph
    · exact hray_ne t ht
    · exact hAsph z hsph
  have hQ_nonempty : Q.Nonempty := ⟨x₀, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [ray]⟩⟩
  obtain ⟨z_min, hz_min, hmin⟩ := hQ_comp.exists_isMinOn hQ_nonempty
    (A_C ^ M).continuous.norm.continuousOn
  let δ_A : ℝ := ‖(A_C ^ M).eval z_min‖
  have hδ_A : 0 < δ_A := norm_pos_iff.mpr (hQ_ne z_min hz_min)
  have hA_low : ∀ z ∈ Q, δ_A ≤ ‖(A_C ^ M).eval z‖ := fun z hz => hmin hz
  -- Upper bound on A_C^k on Q for k < M
  have hAk_bd : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ z ∈ Q, ‖(A_C ^ k).eval z‖ ≤ Mk := fun k => by
    obtain ⟨M0, hM00, hM0⟩ := poly_iter_deriv_bound hQ_comp (A_C ^ k) 0
    exact ⟨M0, hM00, fun z hz => by simpa using hM0 0 le_rfl z hz⟩
  choose Mk hMk0 hMk using hAk_bd
  let M_A : ℝ := ∑ k ∈ Finset.range M, Mk k
  have hM_A0 : 0 ≤ M_A := Finset.sum_nonneg fun k _ => hMk0 k
  -- Uniform annihilator symbol split on Q
  obtain ⟨C_rem, hC_rem0, hsplit⟩ := annihilator_symbol_split A B₁ M hQ_comp
  let b : ℕ := 2 * M
  have hb_pos : 0 < b := by omega
  let D_Q : ℝ := ((2 : ℝ) ^ M * M_A + C_rem) / δ_A
  have hD_Q0 : 0 ≤ D_Q := by positivity
  let α_coeff : ℝ := ρ * (1 + (b : ℝ) * D_Q)
  have hα_coeff0 : 0 ≤ α_coeff := by positivity
  let C_ρ : ℝ := α_coeff * (2 * Real.pi + 1) + (b : ℝ)
  refine ⟨C_ρ, by positivity, fun γ K f hlen hγ hK hode hjet => ?_⟩
  have hKpos : 0 < K := by linarith
  have hKC : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKpos.ne'
  obtain ⟨R, hRbd, hReq⟩ := hsplit γ K hlen hγ hK
  -- Step 3: Pointwise ODE top-derivative bound on Q:
  -- ‖K⁻ᵇ f^(b)(z)‖ ≤ D_Q * ∑_{j < b} ‖K⁻ʲ f^(j)(z)‖
  let J : ℂ → Fin b → ℂ := fun z j => ((K : ℂ) ^ j.val)⁻¹ * (Polynomial.derivative^[j.val] f).eval z
  have htop_bd : ∀ z ∈ Q,
      ‖((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval z‖ ≤ D_Q * ∑ j : Fin b, ‖J z j‖ := by
    intro z hz
    have hev0 := congrArg (Polynomial.eval z) (hReq f)
    rw [hode, eval_zero, eval_add] at hev0
    change (0 : ℂ) = (Polynomial.evalRingHom z) (∑ k ∈ Finset.range (M + 1), _) +
      Polynomial.eval z (Polynomial.C ((K : ℂ)⁻¹) * ∑ l ∈ Finset.range (2 * M), _) at hev0
    rw [map_sum, Finset.sum_range_succ, eval_mul, eval_C] at hev0
    change (0 : ℂ) = (∑ k ∈ Finset.range M, _) +
      ((Polynomial.C ((elemSymm γ (M - M) : ℂ) * ((K : ℂ) ^ (2 * M))⁻¹) * A_C ^ M * Polynomial.derivative^[2 * M] f).eval z) +
      ((K : ℂ)⁻¹) * (Polynomial.evalRingHom z) (∑ l ∈ Finset.range (2 * M), _) at hev0
    rw [map_sum] at hev0
    have htop_eq : (A_C ^ M).eval z * (((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval z) =
        -(∑ k ∈ Finset.range M,
            ((elemSymm γ (M - k) : ℂ) * (A_C ^ k).eval z) *
              (((K : ℂ) ^ (2 * k))⁻¹ * (Polynomial.derivative^[2 * k] f).eval z)) -
        ((K : ℂ)⁻¹) * ∑ l ∈ Finset.range b,
            (R l).eval z * (((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z) := by
      have hsubM : M - M = 0 := Nat.sub_self M
      rw [hsubM, elemSymm_zero, Complex.ofReal_one, one_mul] at hev0
      have htermM : (Polynomial.C (((K : ℂ) ^ (2 * M))⁻¹) * A_C ^ M * Polynomial.derivative^[2 * M] f).eval z =
          (A_C ^ M).eval z * (((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval z) := by
        simp only [eval_mul, eval_C, b]; ring
      have hs1 : ∑ k ∈ Finset.range M,
          (Polynomial.evalRingHom z) (Polynomial.C ((elemSymm γ (M - k) : ℂ) * ((K : ℂ) ^ (2 * k))⁻¹) *
            A_C ^ k * Polynomial.derivative^[2 * k] f) =
          ∑ k ∈ Finset.range M,
            ((elemSymm γ (M - k) : ℂ) * (A_C ^ k).eval z) *
              (((K : ℂ) ^ (2 * k))⁻¹ * (Polynomial.derivative^[2 * k] f).eval z) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change (Polynomial.C _ * A_C ^ k * Polynomial.derivative^[2 * k] f).eval z = _
        simp only [eval_mul, eval_C]; ring
      have hs2 : ∑ l ∈ Finset.range (2 * M),
          (Polynomial.evalRingHom z) (R l * Polynomial.C (((K : ℂ) ^ l)⁻¹) * Polynomial.derivative^[l] f) =
          ∑ l ∈ Finset.range b,
            (R l).eval z * (((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        change (R l * Polynomial.C _ * Polynomial.derivative^[l] f).eval z = _
        simp only [eval_mul, eval_C]; ring
      rw [htermM, hs1, hs2] at hev0
      linear_combination -hev0
    -- Take norms of both sides
    have hnorm_lhs : δ_A * ‖((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval z‖ ≤
        ‖(A_C ^ M).eval z * (((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval z)‖ := by
      conv_rhs => rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA_low z hz) (norm_nonneg _)
    have hnorm_s1 :
        ‖∑ k ∈ Finset.range M,
          ((elemSymm γ (M - k) : ℂ) * (A_C ^ k).eval z) *
            (((K : ℂ) ^ (2 * k))⁻¹ * (Polynomial.derivative^[2 * k] f).eval z)‖ ≤
        (2 : ℝ) ^ M * M_A * ∑ j : Fin b, ‖J z j‖ := by
      calc _ ≤ ∑ k ∈ Finset.range M,
              ‖((elemSymm γ (M - k) : ℂ) * (A_C ^ k).eval z) *
                (((K : ℂ) ^ (2 * k))⁻¹ * (Polynomial.derivative^[2 * k] f).eval z)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range M, ((2 : ℝ) ^ M * Mk k) * (∑ j : Fin b, ‖J z j‖) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkM : k < M := Finset.mem_range.mp hk
            rw [norm_mul, norm_mul]
            have hsig := elemSymm_nonneg_le hγ (M - k)
            rw [hlen] at hsig
            have h1 : ‖(elemSymm γ (M - k) : ℂ)‖ ≤ (2 : ℝ) ^ M := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsig.1]; exact hsig.2
            have h2 : ‖(A_C ^ k).eval z‖ ≤ Mk k := hMk k z hz
            have h3 : ‖((K : ℂ) ^ (2 * k))⁻¹ * (Polynomial.derivative^[2 * k] f).eval z‖ ≤ ∑ j : Fin b, ‖J z j‖ :=
              Finset.single_le_sum (f := fun j : Fin b => ‖J z j‖) (fun j _ => norm_nonneg _)
                (Finset.mem_univ (⟨2 * k, by omega⟩ : Fin b))
            exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
              (mul_nonneg (by positivity) (hMk0 k))
        _ = (2 : ℝ) ^ M * M_A * ∑ j : Fin b, ‖J z j‖ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hnorm_s2 :
        ‖((K : ℂ)⁻¹) * ∑ l ∈ Finset.range b,
          (R l).eval z * (((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z)‖ ≤
        C_rem * ∑ j : Fin b, ‖J z j‖ := by
      rw [norm_mul]
      have hKinv : ‖((K : ℂ)⁻¹)‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
        exact inv_le_one_of_one_le₀ hK
      have hsum_le : ‖∑ l ∈ Finset.range b,
            (R l).eval z * (((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z)‖ ≤
          C_rem * ∑ j : Fin b, ‖J z j‖ := by
        calc _ ≤ ∑ l ∈ Finset.range b,
                ‖(R l).eval z * (((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z)‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.range b, C_rem * ‖((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z‖ := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hRbd l (Finset.mem_range.mp hl) z hz) (norm_nonneg _)
          _ = C_rem * ∑ l ∈ Finset.range b, ‖((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z‖ := by
              rw [← Finset.mul_sum]
          _ = C_rem * ∑ j : Fin b, ‖J z j‖ := by
              congr 1; exact (Fin.sum_univ_eq_sum_range (fun l => ‖((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z‖) b).symm
      calc ‖((K : ℂ)⁻¹)‖ * _ ≤ 1 * (C_rem * ∑ j : Fin b, ‖J z j‖) :=
            mul_le_mul hKinv hsum_le (norm_nonneg _) zero_le_one
        _ = C_rem * ∑ j : Fin b, ‖J z j‖ := one_mul _
    have hcomb : δ_A * ‖((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval z‖ ≤
        ((2 : ℝ) ^ M * M_A + C_rem) * ∑ j : Fin b, ‖J z j‖ := by
      have htri := norm_sub_le
        (-(∑ k ∈ Finset.range M,
            ((elemSymm γ (M - k) : ℂ) * (A_C ^ k).eval z) *
              (((K : ℂ) ^ (2 * k))⁻¹ * (Polynomial.derivative^[2 * k] f).eval z)))
        (((K : ℂ)⁻¹) * ∑ l ∈ Finset.range b,
            (R l).eval z * (((K : ℂ) ^ l)⁻¹ * (Polynomial.derivative^[l] f).eval z))
      rw [← htop_eq, norm_neg] at htri
      linarith
    rw [show D_Q * ∑ j : Fin b, ‖J z j‖ = (((2 : ℝ) ^ M * M_A + C_rem) * ∑ j : Fin b, ‖J z j‖) / δ_A by
      dsimp only [D_Q]; ring]
    exact (le_div_iff₀ hδ_A).mpr (by linarith)
  -- Step 4: Grönwall along any C¹ curve c : ℝ → ℂ in Q of speed ≤ ρ
  have hgronwall_curve : ∀ (c c' : ℝ → ℂ) (T : ℝ), 0 ≤ T →
      (∀ t ∈ Set.Icc (0 : ℝ) T, c t ∈ Q) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (c' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖c' t‖ ≤ ρ) →
      ∑ j : Fin b, ‖J (c T) j‖ ^ 2 ≤ Real.exp (2 * (α_coeff * K) * T) * ∑ j : Fin b, ‖J (c 0) j‖ ^ 2 := by
    intro c c' T hT hcQ hcderiv hcspeed
    let Y : ℝ → Fin b → ℂ := fun t j => J (c t) j
    let Y' : ℝ → Fin b → ℂ := fun t j =>
      c' t * (K : ℂ) * (((K : ℂ) ^ (j.val + 1))⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t))
    refine gronwall_sum_sq (Y := Y) (Y' := Y') (α := α_coeff * K) hT (fun t ht j => ?_) (fun t ht => ?_) (by positivity)
    · have hp : HasDerivAt (fun w : ℂ => ((K : ℂ) ^ j.val)⁻¹ * (Polynomial.derivative^[j.val] f).eval w)
          (((K : ℂ) ^ j.val)⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t)) (c t) := by
        rw [Function.iterate_succ_apply']
        exact (Polynomial.hasDerivAt (Polynomial.derivative^[j.val] f) (c t)).const_mul _
      have hcomp : HasDerivAt (fun s => Y s j)
          (((K : ℂ) ^ j.val)⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t) * c' t) t :=
        hp.comp t (hcderiv t ht)
      convert hcomp using 1
      dsimp only [Y']
      rw [pow_succ]
      field_simp [hKC]
    · -- Bound ∑_j ‖Y'(t) j‖² ≤ (α_coeff * K)² * ∑_j ‖Y(t) j‖²
      have hcs : (∑ j : Fin b, ‖Y t j‖) ^ 2 ≤ (b : ℝ) * ∑ j : Fin b, ‖Y t j‖ ^ 2 := by
        have h0 : 0 ≤ ∑ i : Fin b, ∑ j : Fin b, (‖Y t i‖ - ‖Y t j‖) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i : Fin b, ∑ j : Fin b, (‖Y t i‖ - ‖Y t j‖) ^ 2 =
            2 * ((b : ℝ) * ∑ j : Fin b, ‖Y t j‖ ^ 2 - (∑ j : Fin b, ‖Y t j‖) ^ 2) := by
          simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        linarith
      have hsplit_sum : ∑ j : Fin b, ‖((K : ℂ) ^ (j.val + 1))⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t)‖ ^ 2 ≤
          (1 + (b : ℝ) * D_Q ^ 2) * ∑ j : Fin b, ‖Y t j‖ ^ 2 := by
        -- Split j < b - 1 vs j = b - 1
        have hlast_mem : (⟨b - 1, by omega⟩ : Fin b) ∈ (Finset.univ : Finset (Fin b)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hlast_mem]
        have hrest : ∑ j ∈ Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b),
            ‖((K : ℂ) ^ (j.val + 1))⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t)‖ ^ 2 ≤
            ∑ j : Fin b, ‖Y t j‖ ^ 2 := by
          let emb : Fin b → Fin b := fun j => if h : j.val + 1 < b then ⟨j.val + 1, h⟩ else ⟨0, hb_pos⟩
          have hinj : Set.InjOn emb (Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b) : Set (Fin b)) := by
            intro j₁ hj₁ j₂ hj₂ heq
            have h1 : j₁.val + 1 < b := by
              have hne : j₁ ≠ ⟨b - 1, by omega⟩ := (Finset.mem_erase.mp hj₁).1
              have hne' : j₁.val ≠ b - 1 := fun h => hne (Fin.ext h)
              omega
            have h2 : j₂.val + 1 < b := by
              have hne : j₂ ≠ ⟨b - 1, by omega⟩ := (Finset.mem_erase.mp hj₂).1
              have hne' : j₂.val ≠ b - 1 := fun h => hne (Fin.ext h)
              omega
            dsimp only [emb] at heq
            rw [dite_eq_left h1, dite_eq_left h2] at heq
            have hv : j₁.val + 1 = j₂.val + 1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
          calc ∑ j ∈ Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b),
                ‖((K : ℂ) ^ (j.val + 1))⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t)‖ ^ 2
              = ∑ j ∈ Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b), ‖Y t (emb j)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hlt : j.val + 1 < b := by
                  have hne : j ≠ ⟨b - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
                  have hne' : j.val ≠ b - 1 := fun h => hne (Fin.ext h)
                  omega
                dsimp only [emb, Y, J]
                rw [dite_eq_left hlt]
            _ = ∑ k ∈ (Finset.univ.erase (⟨b - 1, by omega⟩ : Fin b)).image emb, ‖Y t k‖ ^ 2 := by
                rw [Finset.sum_image hinj]
            _ ≤ ∑ k : Fin b, ‖Y t k‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
        have htop_sq : ‖((K : ℂ) ^ ((b - 1) + 1))⁻¹ * (Polynomial.derivative^[(b - 1) + 1] f).eval (c t)‖ ^ 2 ≤
            (b : ℝ) * D_Q ^ 2 * ∑ j : Fin b, ‖Y t j‖ ^ 2 := by
          rw [show (b - 1) + 1 = b by omega]
          have h1 := htop_bd (c t) (hcQ t ht)
          have h2 : ‖((K : ℂ) ^ b)⁻¹ * (Polynomial.derivative^[b] f).eval (c t)‖ ^ 2 ≤
              (D_Q * ∑ j : Fin b, ‖Y t j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          calc _ ≤ D_Q ^ 2 * (∑ j : Fin b, ‖Y t j‖) ^ 2 := by rwa [mul_pow] at h2
            _ ≤ D_Q ^ 2 * ((b : ℝ) * ∑ j : Fin b, ‖Y t j‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = (b : ℝ) * D_Q ^ 2 * ∑ j : Fin b, ‖Y t j‖ ^ 2 := by ring
        nlinarith
      have hfactor : 1 + (b : ℝ) * D_Q ^ 2 ≤ (1 + (b : ℝ) * D_Q) ^ 2 := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
        have hbD : 0 ≤ (b : ℝ) * D_Q := mul_nonneg (by linarith) hD_Q0
        have hb2 : (b : ℝ) * D_Q ^ 2 ≤ (b : ℝ) ^ 2 * D_Q ^ 2 := by
          have : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg D_Q)
        nlinarith
      calc ∑ j : Fin b, ‖Y' t j‖ ^ 2
          = ‖c' t * (K : ℂ)‖ ^ 2 *
              ∑ j : Fin b, ‖((K : ℂ) ^ (j.val + 1))⁻¹ * (Polynomial.derivative^[j.val + 1] f).eval (c t)‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [Y']; rw [norm_mul, mul_pow]
        _ ≤ (ρ * K) ^ 2 * ((1 + (b : ℝ) * D_Q ^ 2) * ∑ j : Fin b, ‖Y t j‖ ^ 2) := by
            have hck : ‖c' t * (K : ℂ)‖ ^ 2 ≤ (ρ * K) ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
              exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hcspeed t ht) hKpos.le) 2
            exact mul_le_mul hck hsplit_sum
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ ≤ (ρ * K) ^ 2 * ((1 + (b : ℝ) * D_Q) ^ 2 * ∑ j : Fin b, ‖Y t j‖ ^ 2) := by
            gcongr
        _ = (α_coeff * K) ^ 2 * ∑ j : Fin b, ‖Y t j‖ ^ 2 := by
            dsimp only [α_coeff]; ring
  -- Step 5: Apply Grönwall along the ray to z₁ = ray 1 ∈ sphere x₀ ρ
  have hjet_sq0 : ∑ j : Fin b, ‖J x₀ j‖ ^ 2 ≤ (b : ℝ) := by
    calc ∑ j : Fin b, ‖J x₀ j‖ ^ 2
        ≤ ∑ _j : Fin b, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [J]
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
          have hj : ‖(Polynomial.derivative^[j.val] f).eval x₀‖ ≤ K ^ j.val := hjet j.val j.isLt
          have hle1 : (K ^ j.val)⁻¹ * ‖(Polynomial.derivative^[j.val] f).eval x₀‖ ≤ 1 := by
            rw [inv_mul_le_one₀ (pow_pos hKpos _)]
            exact hj
          have h0 : 0 ≤ (K ^ j.val)⁻¹ * ‖(Polynomial.derivative^[j.val] f).eval x₀‖ := by positivity
          nlinarith
      _ = (b : ℝ) := by simp
  have hray_bound : ∑ j : Fin b, ‖J (ray 1) j‖ ^ 2 ≤ Real.exp (2 * α_coeff * K) * (b : ℝ) := by
    have hderiv_ray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ray ((ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [ray] using (h1.mul_const ((ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))).const_add x₀
    have hspeed_ray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)‖ ≤ ρ := fun _ _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg := hgronwall_curve ray (fun _ => (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) 1
      zero_le_one (fun t ht => Or.inl ⟨t, ht, rfl⟩) hderiv_ray hspeed_ray
    have hray0 : ray 0 = x₀ := by simp [ray]
    rw [hray0, mul_one, ← mul_assoc] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left hjet_sq0 (Real.exp_pos _).le)
  -- Step 6: Apply Grönwall around sphere x₀ ρ to every z ∈ sphere x₀ ρ
  have hsphere_bound : ∀ z ∈ sphere x₀ ρ, ‖f.eval z‖ ≤ Real.exp (C_ρ * K) := by
    intro z hz
    have hdist : ‖z - x₀‖ = ρ := by simpa [mem_sphere_iff_norm] using hz
    let w : ℂ := (z - x₀) * Complex.exp (-((θ₀ : ℂ) * Complex.I))
    have hw_norm : ‖w‖ = ρ := by
      dsimp only [w]
      rw [norm_mul, hdist, show -((θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    let φ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
    have hφ0 : 0 ≤ φ := by
      dsimp only [φ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg w]
    have hφ_le : φ ≤ 2 * Real.pi := by
      dsimp only [φ]; split_ifs with h
      · linarith [Complex.arg_le_pi w, Real.pi_pos]
      · linarith [Complex.arg_le_pi w]
    let arc : ℝ → ℂ := fun t => x₀ + (ρ : ℂ) * Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)
    have harc0 : arc 0 = ray 1 := by simp [arc, ray]
    have harcφ : arc φ = z := by
      have hexp_φ : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
        dsimp only [φ]; split_ifs
        · rfl
        · push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hw_eq : w = (ρ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
        rw [← hw_norm]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
      dsimp only [arc]
      rw [show ((θ₀ + φ : ℝ) : ℂ) * Complex.I = (θ₀ : ℂ) * Complex.I + (φ : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, hexp_φ]
      calc x₀ + (ρ : ℂ) * (Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp ((Complex.arg w : ℂ) * Complex.I))
          = x₀ + Complex.exp ((θ₀ : ℂ) * Complex.I) * ((ρ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by ring
        _ = x₀ + Complex.exp ((θ₀ : ℂ) * Complex.I) * w := by rw [← hw_eq]
        _ = x₀ + (z - x₀) * (Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp (-((θ₀ : ℂ) * Complex.I))) := by
            dsimp only [w]; ring
        _ = z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, add_sub_cancel]
    have harcQ : ∀ t ∈ Set.Icc (0 : ℝ) φ, arc t ∈ Q := fun t _ => by
      refine Or.inr ?_
      rw [mem_sphere_iff_norm]
      dsimp only [arc]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harc_deriv : ∀ t ∈ Set.Icc (0 : ℝ) φ,
        HasDerivAt arc ((ρ : ℂ) * (Complex.I * Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (((θ₀ + s : ℝ) : ℂ) * Complex.I)) Complex.I t := by
        have hlin : HasDerivAt (fun s : ℝ => (θ₀ : ℂ) + (s : ℂ)) 1 t :=
          (Complex.ofRealCLM.hasDerivAt).const_add (θ₀ : ℂ)
        simpa [Complex.ofReal_add] using hlin.mul_const Complex.I
      have h2 := h1.cexp.const_mul (ρ : ℂ)
      convert h2.const_add x₀ using 1
      ring
    have harc_speed : ∀ t ∈ Set.Icc (0 : ℝ) φ,
        ‖(ρ : ℂ) * (Complex.I * Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))‖ ≤ ρ := fun _ _ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
        Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg := hgronwall_curve arc
      (fun t => (ρ : ℂ) * (Complex.I * Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)))
      φ hφ0 harcQ harc_deriv harc_speed
    rw [harc0, harcφ] at hg
    have hnorm_sq : ‖f.eval z‖ ^ 2 ≤ Real.exp (2 * C_ρ * K) := by
      have hf0 : ‖f.eval z‖ ^ 2 ≤ ∑ j : Fin b, ‖J z j‖ ^ 2 := by
        have := Finset.single_le_sum (f := fun j : Fin b => ‖J z j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (⟨0, hb_pos⟩ : Fin b))
        simpa [J] using this
      have hb_exp : (b : ℝ) ≤ Real.exp (2 * (b : ℝ) * K) := by
        have h1 : (b : ℝ) ≤ (b : ℝ) * (2 * K) := by nlinarith
        have h2 : (b : ℝ) * (2 * K) + 1 ≤ Real.exp (2 * (b : ℝ) * K) := by
          have := Real.add_one_le_exp (2 * (b : ℝ) * K); linarith
        linarith
      calc ‖f.eval z‖ ^ 2
          ≤ Real.exp (2 * (α_coeff * K) * φ) * (Real.exp (2 * α_coeff * K) * (b : ℝ)) :=
            hf0.trans (hg.trans (mul_le_mul_of_nonneg_left hray_bound (Real.exp_pos _).le))
        _ ≤ Real.exp (2 * (α_coeff * K) * (2 * Real.pi)) *
              (Real.exp (2 * α_coeff * K) * Real.exp (2 * (b : ℝ) * K)) := by
            have h1 : Real.exp (2 * (α_coeff * K) * φ) ≤ Real.exp (2 * (α_coeff * K) * (2 * Real.pi)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hφ_le (by positivity))
            exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hb_exp (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * C_ρ * K) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; dsimp only [C_ρ]; ring
    have hsq_eq : Real.exp (2 * C_ρ * K) = (Real.exp (C_ρ * K)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq_eq] at hnorm_sq
    nlinarith [norm_nonneg (f.eval z), Real.exp_pos (C_ρ * K)]
  -- Step 7: Maximum modulus extends from sphere x₀ ρ to closedBall x₀ ρ!
  intro z hz
  have hdiff : DiffContOnCl ℂ (fun w => f.eval w) (ball x₀ ρ) :=
    f.differentiable.differentiableOn.diffContOnCl
  have hcl : z ∈ closure (ball x₀ ρ) := by rwa [closure_ball x₀ hρ.ne']
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff
    (fun w hw => hsphere_bound w (frontier_ball_subset_sphere hw)) hcl

/-- **Cauchy derivative lower bound (Equation (2.5)):**
If `max_{j < b} ‖f^{(j)}(x₀)‖ / K^j = 1`, `1 ≤ K`, `0 < δ`, and `1 ≤ b`, then there exists
`z ∈ closedBall x₀ δ` with `min 1 (δ ^ (b - 1)) / (b - 1)! ≤ ‖f.eval z‖`. -/
theorem cauchy_lower_of_jet_norm {b : ℕ} (_hb : 1 ≤ b) {f : Polynomial ℂ} {x₀ : ℂ}
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hjet : ∃ j₀ : Fin b, ‖(Polynomial.derivative^[j₀.val] f).eval x₀‖ = K ^ j₀.val) :
    ∃ z ∈ closedBall x₀ δ,
      min 1 (δ ^ (b - 1)) / (Nat.factorial (b - 1) : ℝ) ≤ ‖f.eval z‖ := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall x₀ δ).exists_isMaxOn
    (nonempty_closedBall.mpr hδ.le) f.continuous.norm.continuousOn
  refine ⟨z, hz, ?_⟩
  obtain ⟨j₀, hj₀⟩ := hjet
  have hdiff : DiffContOnCl ℂ (fun w => f.eval w) (ball x₀ δ) :=
    f.differentiable.differentiableOn.diffContOnCl
  have hsphere : ∀ w ∈ sphere x₀ δ, ‖f.eval w‖ ≤ ‖f.eval z‖ := fun w hw =>
    hmax (sphere_subset_closedBall hw)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j₀.val hδ hdiff hsphere
  rw [iteratedDeriv_poly_eval, hj₀] at hcauchy
  have hfac_pos : (0 : ℝ) < (Nat.factorial j₀.val : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_le : (Nat.factorial j₀.val : ℝ) ≤ (Nat.factorial (b - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_sub_one_of_lt j₀.isLt)
  have hδK : min 1 (δ ^ (b - 1)) ≤ (δ * K) ^ j₀.val := by
    rw [mul_pow]
    have hKpow : 1 ≤ K ^ j₀.val := one_le_pow₀ hK
    have hδpow : min 1 (δ ^ (b - 1)) ≤ δ ^ j₀.val := by
      by_cases hδ1 : 1 ≤ δ
      · exact (min_le_left _ _).trans (one_le_pow₀ hδ1)
      · push Not at hδ1
        exact (min_le_right _ _).trans (pow_le_pow_of_le_one hδ.le hδ1.le (Nat.le_sub_one_of_lt j₀.isLt))
    nlinarith [pow_nonneg hδ.le j₀.val]
  have hmul : δ ^ j₀.val * K ^ j₀.val ≤ (Nat.factorial j₀.val : ℝ) * ‖f.eval z‖ := by
    have := (le_div_iff₀ (pow_pos hδ j₀.val)).mp hcauchy
    linarith
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (b - 1)))]
  calc min 1 (δ ^ (b - 1))
      ≤ (δ * K) ^ j₀.val := hδK
    _ = δ ^ j₀.val * K ^ j₀.val := mul_pow δ K j₀.val
    _ ≤ (Nat.factorial j₀.val : ℝ) * ‖f.eval z‖ := hmul
    _ ≤ (Nat.factorial (b - 1) : ℝ) * ‖f.eval z‖ :=
        mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
    _ = ‖f.eval z‖ * (Nat.factorial (b - 1) : ℝ) := mul_comm _ _

/-! ### 4. Ratio powers induction (Equation (2.9)) -/

/-- If `K m → ∞`, `f m` are nonvanishing on an open set `U`, and `f_m' / (K_m f_m) → H` uniformly
on every compact subset of `U` (where `H` is continuous on `U`), then for every `l : ℕ`,
`R_{m,l}(z) := f_m^{(l)}(z) / (K_m^l f_m(z)) → H(z)^l` uniformly on every compact subset of `U`. -/
theorem ratio_powers_tendsto {U : Set ℂ} (hU : IsOpen U) {f : ℕ → Polynomial ℂ} {K : ℕ → ℝ}
    {H : ℂ → ℂ} (hK_lim : Tendsto K atTop atTop) (hH_cont : ContinuousOn H U)
    (hne : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ U → ∀ᶠ (m : ℕ) in atTop, ∀ z ∈ Q, (f m).eval z ≠ 0)
    (h1 : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ U →
      TendstoUniformlyOn (fun m z => (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)) H atTop Q) :
    ∀ l : ℕ, ∀ Q : Set ℂ, IsCompact Q → Q ⊆ U →
      TendstoUniformlyOn
        (fun m z => (Polynomial.derivative^[l] (f m)).eval z / (((K m : ℂ) ^ l) * (f m).eval z))
        (fun z => H z ^ l) atTop Q := by
  intro l
  induction l with
  | zero =>
    intro Q hQ hQU
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hne Q hQ hQU] with m hm z hz
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, div_self (hm z hz), dist_self]
    exact hε
  | succ l ih =>
    intro Q hQ hQU
    -- Pick a compact thickening Q_δ ⊆ U around Q so Cauchy's derivative bound controls R'_{m,l} on Q!
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨δ, hδpos, hδsub⟩ := hQ.exists_thickening_subset_open hU hQU
      let ε₀ : ℝ := δ / 2
      have hε₀ : 0 < ε₀ := half_pos hδpos
      let Q' : Set ℂ := Metric.cthickening ε₀ Q
      have hQ'_comp : IsCompact Q' := hQ.cthickening
      have hQ'_sub : Q' ⊆ U := (Metric.cthickening_subset_thickening' hδpos (half_lt_self hδpos) Q).trans hδsub
      have hball_sub : ∀ z ∈ Q, closedBall z ε₀ ⊆ Q' := fun z hz =>
        Metric.closedBall_subset_cthickening hz ε₀
      let R : ℕ → ℂ → ℂ := fun m z =>
        (Polynomial.derivative^[l] (f m)).eval z / (((K m : ℂ) ^ l) * (f m).eval z)
      have hR_lim : TendstoUniformlyOn R (fun z => H z ^ l) atTop Q' := ih Q' hQ'_comp hQ'_sub
      -- Uniform bound M on ‖R m‖ on Q' for large m
      obtain ⟨z_max, _, hH_max⟩ := hQ'_comp.exists_isMaxOn (hQne.mono (Metric.self_subset_cthickening (E := Q)))
        ((hH_cont.mono hQ'_sub).pow l).norm
      let M_H : ℝ := ‖H z_max ^ l‖ + 1
      have hR_bdd : ∀ᶠ (m : ℕ) in atTop, ∀ z ∈ Q', ‖R m z‖ ≤ M_H := by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hR_lim 1 zero_lt_one] with m hm z hz
        have h1' : ‖H z ^ l - R m z‖ < 1 := by simpa [dist_eq_norm] using hm z hz
        have h2' : ‖H z ^ l‖ ≤ ‖H z_max ^ l‖ := hH_max hz
        have htri := norm_sub_norm_le (R m z) (H z ^ l)
        rw [norm_sub_rev] at htri
        dsimp only [M_H]; linarith
      -- Product rule: R_{m, l+1}(z) = K_m⁻¹ * deriv (R m) z + R m z * R_{m, 1}(z)
      have hR_deriv_id : ∀ᶠ (m : ℕ) in atTop, ∀ z ∈ Q,
          (Polynomial.derivative^[l + 1] (f m)).eval z / (((K m : ℂ) ^ (l + 1)) * (f m).eval z) =
            ((K m : ℂ)⁻¹) * deriv (R m) z +
              R m z * ((f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)) ∧
          ‖deriv (R m) z‖ ≤ M_H / ε₀ := by
        have hK1 : ∀ᶠ (m : ℕ) in atTop, (1 : ℝ) ≤ K m := (Filter.tendsto_atTop.mp hK_lim) 1
        filter_upwards [hK1, hne Q' hQ'_comp hQ'_sub, hR_bdd] with m hKm hne_m hbdd_m z hz
        have hKm0 : (K m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hball_ne : ∀ w ∈ closedBall z ε₀, (f m).eval w ≠ 0 := fun w hw => hne_m w (hball_sub z hz hw)
        have hfz : (f m).eval z ≠ 0 := hball_ne z (mem_closedBall_self hε₀.le)
        -- Differentiability of R m on closedBall z ε₀
        have hdiff_R : ∀ w ∈ closedBall z ε₀,
            HasDerivAt (R m)
              (((Polynomial.derivative^[l + 1] (f m)).eval w * (f m).eval w -
                (Polynomial.derivative^[l] (f m)).eval w * (f m).derivative.eval w) /
                (((K m : ℂ) ^ l) * ((f m).eval w) ^ 2)) w := by
          intro w hw
          have hnum : HasDerivAt (fun ζ => (Polynomial.derivative^[l] (f m)).eval ζ)
              ((Polynomial.derivative^[l + 1] (f m)).eval w) w := by
            rw [Function.iterate_succ_apply']
            exact Polynomial.hasDerivAt (Polynomial.derivative^[l] (f m)) w
          have hden : HasDerivAt (fun ζ => ((K m : ℂ) ^ l) * (f m).eval ζ)
              (((K m : ℂ) ^ l) * (f m).derivative.eval w) w :=
            (Polynomial.hasDerivAt (f m) w).const_mul ((K m : ℂ) ^ l)
          have hden_ne : ((K m : ℂ) ^ l) * (f m).eval w ≠ 0 :=
            mul_ne_zero (pow_ne_zero l hKm0) (hball_ne w hw)
          have hd := hnum.div hden hden_ne
          convert hd using 1
          field_simp [hKm0, hball_ne w hw]
        constructor
        · rw [(hdiff_R z (mem_closedBall_self hε₀.le)).deriv]
          dsimp only [R]
          rw [pow_succ]
          field_simp [hKm0, hfz]
          ring
        · have hdiffOn : DiffContOnCl ℂ (R m) (ball z ε₀) := by
            have hd : DifferentiableOn ℂ (R m) (closedBall z ε₀) := fun w hw =>
              (hdiff_R w hw).differentiableAt.differentiableWithinAt
            exact (hd.mono closure_ball_subset_closedBall).diffContOnCl
          have hsph : ∀ w ∈ sphere z ε₀, ‖R m w‖ ≤ M_H := fun w hw =>
            hbdd_m w (hball_sub z hz (sphere_subset_closedBall hw))
          simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε₀ hdiffOn hsph
      -- Combine: K_m⁻¹ * deriv (R m) → 0 uniformly on Q, and R m * R_{m,1} → H^l * H = H^(l+1) uniformly on Q!
      have hR1_Q : TendstoUniformlyOn (fun m z => (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)) H atTop Q :=
        h1 Q hQ hQU
      have hRl_Q : TendstoUniformlyOn R (fun z => H z ^ l) atTop Q :=
        hR_lim.mono (Metric.self_subset_cthickening (E := Q))
      have hH_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ z ∈ Q, ‖H z‖ ≤ M₁ ∧ ‖H z ^ l‖ ≤ M₁ := by
        obtain ⟨z₁, _, hm1⟩ := hQ.exists_isMaxOn hQne (hH_cont.mono hQU).norm
        obtain ⟨z₂, _, hm2⟩ := hQ.exists_isMaxOn hQne ((hH_cont.mono hQU).pow l).norm
        exact ⟨max ‖H z₁‖ ‖H z₂ ^ l‖, le_trans (norm_nonneg _) (le_max_left _ _),
          fun z hz => ⟨(hm1 hz).trans (le_max_left _ _), (hm2 hz).trans (le_max_right _ _)⟩⟩
      obtain ⟨M₁, hM₁0, hM₁⟩ := hH_bdd
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hterm1 : ∀ᶠ (m : ℕ) in atTop, ∀ z ∈ Q, ‖((K m : ℂ)⁻¹) * deriv (R m) z‖ < ε / 3 := by
        have hKbig : ∀ᶠ (m : ℕ) in atTop, (3 * (M_H / ε₀ + 1)) / ε < K m :=
          (Filter.tendsto_atTop.mp hK_lim) ((3 * (M_H / ε₀ + 1)) / ε + 1) |>.mono fun m hm => by linarith
        filter_upwards [hKbig, hR_deriv_id] with m hKm hdm z hz
        have hM_H0 : 0 ≤ M_H := by dsimp only [M_H]; positivity
        have hKm_pos : 0 < K m := lt_of_le_of_lt (by positivity) hKm
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKm_pos]
        calc (K m)⁻¹ * ‖deriv (R m) z‖
            ≤ (K m)⁻¹ * (M_H / ε₀) := mul_le_mul_of_nonneg_left (hdm z hz).2 (inv_nonneg.mpr hKm_pos.le)
          _ < (K m)⁻¹ * (M_H / ε₀ + 1) := by
              have : 0 < (K m)⁻¹ := inv_pos.mpr hKm_pos
              nlinarith
          _ < ε / 3 := by
              rw [inv_mul_lt_iff₀ hKm_pos]
              have := (div_lt_iff₀ hε).mp hKm
              linarith
      let δ₁ : ℝ := min 1 (ε / (3 * (M₁ + 1)))
      have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
      let δ₂ : ℝ := ε / (3 * (M₁ + 1))
      have hδ₂ : 0 < δ₂ := by positivity
      filter_upwards [hterm1, hR_deriv_id,
        Metric.tendstoUniformlyOn_iff.mp hRl_Q δ₁ hδ₁,
        Metric.tendstoUniformlyOn_iff.mp hR1_Q δ₂ hδ₂] with m hm1 hdm hml hmR1 z hz
      rw [(hdm z hz).1, dist_eq_norm, pow_succ]
      have hdiff_split : H z ^ l * H z - (((K m : ℂ)⁻¹) * deriv (R m) z +
          R m z * ((f m).derivative.eval z / ((K m : ℂ) * (f m).eval z))) =
          -(((K m : ℂ)⁻¹) * deriv (R m) z) +
          (H z ^ l - R m z) * H z +
          R m z * (H z - (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)) := by ring
      rw [hdiff_split]
      have h1_lt : ‖-(((K m : ℂ)⁻¹) * deriv (R m) z)‖ < ε / 3 := by
        rw [norm_neg]; exact hm1 z hz
      have h2_lt : ‖(H z ^ l - R m z) * H z‖ < ε / 3 := by
        rw [norm_mul]
        have hd : ‖H z ^ l - R m z‖ < δ₁ := by simpa [dist_eq_norm] using hml z hz
        calc ‖H z ^ l - R m z‖ * ‖H z‖
            ≤ ‖H z ^ l - R m z‖ * M₁ := mul_le_mul_of_nonneg_left (hM₁ z hz).1 (norm_nonneg _)
          _ < δ₁ * (M₁ + 1) := by nlinarith [norm_nonneg (H z ^ l - R m z)]
          _ ≤ (ε / (3 * (M₁ + 1))) * (M₁ + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ = ε / 3 := by field_simp [show M₁ + 1 ≠ 0 by linarith]
      have h3_lt : ‖R m z * (H z - (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z))‖ < ε / 3 := by
        rw [norm_mul]
        have hd1 : ‖H z ^ l - R m z‖ < 1 := (by simpa [dist_eq_norm] using hml z hz : _ < δ₁).trans_le (min_le_left _ _)
        have hRm_bd : ‖R m z‖ ≤ M₁ + 1 := by
          have htri := norm_sub_norm_le (R m z) (H z ^ l)
          rw [norm_sub_rev] at htri
          linarith [(hM₁ z hz).2]
        have hd2 : ‖H z - (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)‖ < δ₂ := by
          simpa [dist_eq_norm] using hmR1 z hz
        calc ‖R m z‖ * ‖H z - (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)‖
            ≤ (M₁ + 1) * ‖H z - (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)‖ :=
              mul_le_mul_of_nonneg_right hRm_bd (norm_nonneg _)
          _ < (M₁ + 1) * δ₂ := mul_lt_mul_of_pos_left hd2 (by linarith)
          _ = ε / 3 := by dsimp only [δ₂]; field_simp [show M₁ + 1 ≠ 0 by linarith]
      have h12 := norm_add_le
        (-(((K m : ℂ)⁻¹) * deriv (R m) z) + (H z ^ l - R m z) * H z)
        (R m z * (H z - (f m).derivative.eval z / ((K m : ℂ) * (f m).eval z)))
      have h1' := norm_add_le (-(((K m : ℂ)⁻¹) * deriv (R m) z)) ((H z ^ l - R m z) * H z)
      linarith

end SpechtDisk
