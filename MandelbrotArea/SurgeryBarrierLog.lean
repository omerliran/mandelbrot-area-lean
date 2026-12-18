module

public import MandelbrotArea.SurgeryBarrierRoots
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
# Every small derivative forces off-center access to its zeros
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

open Sublevel

open scoped Classical

public lemma log_price (h : 0 ≤ u) : Real.log (price u) ≤ 2*Real.sqrt u := by
  have p := Real.sqrt_nonneg u
  have q := Real.sq_sqrt h
  have j := Real.sum_le_exp_of_nonneg p 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at j
  have t : Real.sqrt (1+u) ≤ 1+u/2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [sq_nonneg u]
  rw [price,Real.log_pow]
  norm_num
  have v : Real.sqrt (1+u) + Real.sqrt u ≤ Real.exp (Real.sqrt u) := by
    linarith only [q,j,t]
  have y := Real.log_le_log (by positivity) v
  rw [Real.log_exp] at y
  linarith only [y]

/-- Inradius is computed in the true component at the root. The
radius is allowed to vary with the root. -/
public theorem logarithmic (s : c ∉ attracting) (p : 0 < n) (v : ‖dyn c n‖ < B) :
    Real.log (B/‖dyn c n‖) ≤
      2 * ∑ V ∈ roots c n B, ((n/period V:ℕ):ℝ) * Real.sqrt (ratio c n B V) := by
  have g := (norm_nonneg _).trans_lt v
  have d : 0 < ‖dyn c n‖ := norm_pos_iff.mpr
    (dyn_before_return (fun i _ ↦ Distortion.noncentral s i))
  have t := Real.log_le_log (div_pos g d) ((div_le_iff₀ d).mpr (radial s p v))
  have x (V) (m : V ∈ roots c n B) : price (ratio c n B V)^(n/period V) ≠ 0 :=
    pow_ne_zero _ (one_pos.trans_le (unit (ratio_pos s m).le)).ne'
  rw [Real.log_prod x] at t
  rw [Finset.mul_sum]
  refine t.trans (Finset.sum_le_sum fun V m ↦ ?_)
  rw [Real.log_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (log_price (ratio_pos s m).le) (by positivity)
end Barrier

end
end MandelbrotArea.Periods.Surgery
