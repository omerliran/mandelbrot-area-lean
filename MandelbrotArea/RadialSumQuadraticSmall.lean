module

public import MandelbrotArea.RadialSumQuadraticVanishing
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An unconditional little-o estimate for the discrepancy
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

public theorem small_gap (U : ↑components) (e : 0 < x) :
    ∀ᶠ q : ℕ in atTop, ∀ S : Finset Turn, (∀ v ∈ S, q < orderOf v.val) →
      (q:ℝ)*(∑ v ∈ S, ‖forcedTerm U v-slopeTerm U v‖) < x := by
  obtain ⟨M,h⟩ := envelope_exists U
  filter_upwards [variable_area U h.1 (half_pos e),
    (power_area M).eventually (gt_mem_nhds (half_pos e)),
    eventually_gt_atTop 0] with q a b p S l
  have t := a S l
  refine (mul_le_mul_of_nonneg_left (finite_gap h p S l) (Nat.cast_nonneg q)).trans_lt ?_
  rw [mul_add,mul_left_comm (q:ℝ) M,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  exact (add_lt_add b t).trans_eq (add_halves x)

public theorem forced_iff (U : ↑components) :
    Summable (forcedTerm U) ↔ Summable (slopeProduct U) := by
  constructor
  · intro t
    exact (t.sub (slope_difference U)).norm.congr fun v ↦ by
      rw [sub_sub_cancel,slope_norm]
  intro t
  have s : Summable (slopeTerm U) := (t.congr (fun v ↦ (slope_norm U v).symm)).of_norm
  exact ((slope_difference U).add s).congr fun v ↦ sub_add_cancel _ _

public theorem real_iff (U : ↑components) :
    Summable (totalBend U) ↔ Summable fun v : Turn ↦ pairing (target (U,v)) 1 := by
  constructor
  · intro t
    exact (t.sub (inherited_summable U)).congr fun v ↦ add_sub_cancel_right _ _
  exact fun t ↦ t.add (inherited_summable U)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
