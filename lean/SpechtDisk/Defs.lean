module

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Binomial

@[expose] public section

/-!
# Core Definitions for Bounded-Disk Zero Theorems for Classical Orthogonal Expansions

This file defines:
- zero counts with multiplicity in open and closed complex disks (`rootCountInBall`,
  `rootCountInClosedBall`),
- Bochner Sturm--Liouville differential polynomial systems (`IsBochnerSystem`), and
- the three classical orthogonal polynomial bases: physicists' Hermite (`physicistsHermite`),
  generalized Laguerre (`genLaguerre`), and Jacobi (`jacobiPoly`).
-/

noncomputable section

open Polynomial Finset

namespace SpechtDisk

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

end SpechtDisk
