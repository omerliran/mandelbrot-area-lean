module

public import MandelbrotArea.SurgeryInducedPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Real Chebyshev tests at dyadic degrees for potential barriers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

/-- Shifted Chebyshev polynomial $T_{2^n}(1-2u)$. -/
@[expose] public def wave : ℕ → ℝ → ℝ
  | 0, u => 1-2*u
  | n+1, u => 2*(wave n u)^2-1

@[expose] public def slope : ℕ → ℝ → ℝ
  | 0, _ => -2
  | n+1, u => 4*wave n u*slope n u

public lemma derived (n : ℕ) (u : ℝ) :
    HasDerivAt (wave n) (slope n u) u := by
  induction n with
  | zero =>
    simpa only [wave,slope,one_mul,mul_one] using
      (((hasDerivAt_id' u).const_mul (2:ℝ)).const_sub (1:ℝ))
  | succ n ih =>
    have t := ((ih.pow 2).const_mul (2:ℝ)).sub_const (1:ℝ)
    rw [slope,show 4*wave n u*slope n u = 2*((2:ℕ)*wave n u^(2-1)*slope n u) by norm_num;ring]
    exact t

public lemma identity (n : ℕ) (u : ℝ) :
    ((2:ℝ)^n)^2 * (1-(wave n u)^2) = u*(1-u)*(slope n u)^2 := by
  induction n with
  | zero => rw [wave,slope];ring
  | succ n ih =>
    rw [wave,slope,pow_succ]
    linear_combination 16*(wave n u)^2 * ih

public lemma high (n : ℕ) (u : ℝ) : 1/2 ≤ |wave n u| ∨ (2:ℝ)^n ≤ |slope n u| := by
  by_contra! t
  have k := pow_lt_pow_left₀ t.1 (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have j := pow_lt_pow_left₀ t.2 (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at k j
  have p := mul_lt_mul_of_pos_left k (sq_pos_of_pos (show 0 < (2:ℝ)^n by positivity))
  have a : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
  linarith only [p,j,identity n u,mul_le_mul_of_nonneg_right a (sq_nonneg (slope n u)),
    sq_nonneg ((2:ℝ)^n)]

/-- Price of displacing a zero by a radius-to-distance ratio $u$. -/
@[expose] public def price (u : ℝ) := (Real.sqrt (1+u) + Real.sqrt u)^2

public lemma unit (h : 0 ≤ u) : 1 ≤ price u := by
  have t := Real.sqrt_nonneg u
  have y := Real.sqrt_nonneg (1+u)
  unfold price
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1+u by linarith),mul_nonneg t y,sq_nonneg (Real.sqrt u),h]

public lemma sum_price (h : 0 ≤ u) : price u + (price u)⁻¹ = 2*(1+2*u) := by
  have j := Real.sq_sqrt h
  have k := Real.sq_sqrt (show 0 ≤ 1+u by linarith)
  have l : (price u)⁻¹ = (Real.sqrt (1+u) - Real.sqrt u)^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [price,← mul_pow,← sq_sub_sq,j,k]
    ring
  rw [l,price]
  linarith only [j,k]

public theorem outside (h : 0 ≤ u) (n : ℕ) :
    wave n (-u) ≤ price u ^ (2^n) := by
  have e : 2*wave n (-u) = price u ^ (2^n) + (price u ^ (2^n))⁻¹ := by
    induction n with
    | zero => simp only [wave,pow_zero,pow_one,sum_price h];ring
    | succ n ih =>
      have p := one_pos.trans_le (unit h)
      have y : price u ^ (2^n) ≠ 0 := by positivity
      rw [wave,pow_succ (2:ℕ) n,pow_mul,← inv_pow]
      linarith only [congrArg (fun t : ℝ ↦ t^2) ih,mul_inv_cancel₀ y]
  have a := one_le_pow₀ (unit h) (n:=2^n)
  linarith only [e,a,inv_le_one_of_one_le₀ a]

end Barrier

end
end MandelbrotArea.Periods.Surgery
