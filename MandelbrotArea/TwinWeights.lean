module

public import MandelbrotArea.MixedReturn
public import MandelbrotArea.PrecriticalBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One inequality for a preimage's location and derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c y v : ℂ} {i : ℕ} {R τ σ : ℝ} {f g : ℂ → ℂ}
open Expansion Julia Envelope Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

/-- This quantity uses the critical return itself as the unit of length. -/
@[expose] public def twinSize (c : ℂ) (i : ℕ) (y : ℂ) :=
  1 + ‖mulAt c y (i+1)‖^2 + ‖y‖^2 / ‖critical i c‖^2

@[expose] public def allowance (α C τ σ : ℝ) :=
  4 + 33554432/τ + 268435456*(1 + 16 * jointBound α C τ σ)^2

@[expose] public def twinBound (α C τ σ : ℝ) :=
  2048 * (limit C * allowance α C τ σ ^ exponent α / ((σ/2)*τ))

public lemma Saving.twinBound_pos (d : Saving α C) (q : 0 < τ) (u : Short σ τ) :
    0 < twinBound α C τ σ := by
  have := d.pos
  have := u.1
  unfold twinBound allowance limit
  positivity

public lemma twinSize_one (c : ℂ) (i : ℕ) (y : ℂ) : 1 ≤ twinSize c i y := by
  unfold twinSize
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

variable {w : ℝ}

namespace Controlled
variable (h : Controlled c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (p : 0 < R) (q : 0 < τ) (u : Short σ τ)
    (m : quad c y = g 0)
include h s d p q u m

public lemma relative_weight :
    w^2 * (‖y‖^2 / ‖critical i c‖^2) ≤ 268435456*(1 + 16 * jointBound α C τ σ)^2 := by
  have b := h.comparable s d p q u
  have a := norm_pos_iff.mpr (s.no_center i)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),(square_phase i m).1,
    ← dist_eq_norm,dist_comm]
  linarith only [h.depth_upper,mul_le_mul_of_nonneg_left h.relative h.pos.le,
    pow_le_pow_left₀ p.le b 2]

public lemma twin_weight : w^2 * twinSize c i y ≤ allowance α C τ σ := by
  have t := h.product
  have r : w^2 * phaseValue c i (g 0) ≤ 8388608/τ := by
    rw [le_div_iff₀ q]
    linarith
  rw [twinSize,(square_phase i m).2,allowance,show 33554432/τ = 4*(8388608/τ) by ring]
  linarith only [r,h.relative_weight s d p q u m,pow_le_pow_left₀ h.pos.le h.small 2]

public lemma twin :
    ‖dyn c (i+1)‖ * twinSize c i y ^ exponent α ≤ twinBound α C τ σ := by
  have a := h.pos
  have b := u.1
  have z := one_pos.trans_le (twinSize_one c i y)
  have t := Real.rpow_le_rpow (by positivity) (h.twin_weight s d p q u m) d.exponent_pos.le
  rw [Real.mul_rpow (by positivity) z.le,← Real.rpow_two,← Real.rpow_mul a.le,
    show 2 * exponent α = 1-α/2 by unfold exponent; ring] at t
  have k : 0 ≤ limit C := by have := d.pos; unfold limit; positivity
  have j := Real.rpow_nonneg z.le (exponent α)
  have l : R * ‖dyn c i‖ * twinSize c i y ^ exponent α ≤
      limit C * allowance α C τ σ ^ exponent α / ((σ/2)*τ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left t k,mul_le_mul_of_nonneg_right h.cost j]
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,twinBound]
  linarith only [l,mul_le_mul_of_nonneg_right h.toVisit.near.le (mul_nonneg (norm_nonneg (dyn c i)) j)]

end Controlled

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
