module

public import MandelbrotArea.RadialSumQuadraticBand
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Separation from the cusp at all exact orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn}

public lemma turn_order_ge_two (v : Turn) : (2:ℝ) ≤ orderOf v.val := by
  exact_mod_cast (show 2 ≤ orderOf v.val from v.property)

public lemma turn_order_pos (v : Turn) : (0:ℝ) < orderOf v.val := by linarith [turn_order_ge_two v]

private lemma gap_power (v : Turn) (k : ℕ) :
    ‖1-v.val^k‖ ≤ (k:ℝ)*‖1-v.val‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (1:ℂ)-v.val^(k+1) = (1-v.val)+(1-v.val^k)*v.val by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,unit_norm,mul_one,Nat.cast_succ]
    linarith only [ih]

/-- A chord estimate without choosing a branch of the angle. -/
public theorem turn_gap (v : Turn) :
    1 ≤ (orderOf v.val:ℝ)*‖v.val-1‖ := by
  let q := orderOf v.val
  have eq : ∑ i ∈ Finset.range q, (1-v.val^i) = (q:ℂ) := by
    rw [Finset.sum_sub_distrib,(IsPrimitiveRoot.orderOf v.val).geom_sum_eq_zero v.property]
    simp
  have a : (q:ℝ) ≤ ∑ _i ∈ Finset.range q, (q:ℝ)*‖1-v.val‖ := by
    calc
      _ = ‖∑ i ∈ Finset.range q, (1-v.val^i)‖ := by rw [eq,Complex.norm_natCast]
      _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦
        (gap_power v i).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.mem_range.mp hi).le) (norm_nonneg _)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,norm_sub_rev] at a
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact a) (turn_order_pos v)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
