module

public import MandelbrotArea.RadialSumQuadraticCharts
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

/-!
# Summability over all genuine parents and attachment angles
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

@[expose] public def treeArea (U : ↑components) := π*value (chart U)
@[expose] public def localArea (U : ↑components) := π*energy (chart U)
@[expose] public def childArea (e : Edge) := π*value (shift e.2 (chart e.1))

public lemma treeArea_nonneg (U : ↑components) : 0 ≤ treeArea U :=
  mul_nonneg Real.pi_pos.le (value_ge _)

public lemma localArea_le (U : ↑components) : localArea U ≤ volume.real U.val :=
  sub_nonneg.mp (tail_nonneg U)

public lemma treeArea_bound (U : ↑components) : treeArea U ≤ bound*volume.real U.val := by
  have d := mul_le_mul_of_nonneg_left (value_le (chart U)) Real.pi_pos.le
  rw [mul_left_comm] at d
  exact d.trans (mul_le_mul_of_nonneg_left (localArea_le U) (zero_lt_one.trans bound_one).le)

public lemma localArea_sum : Summable localArea :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg Real.pi_pos.le (energy_ge _))
    localArea_le component_total.summable

public lemma treeArea_sum : Summable treeArea :=
  Summable.of_nonneg_of_le treeArea_nonneg treeArea_bound (component_total.summable.mul_left bound)

public lemma childArea_of (U : ↑components) :
    HasSum (fun w ↦ childArea (U,w)) (treeArea U-localArea U) := by
  rw [treeArea,localArea,← mul_sub]
  exact (value_sum (chart U)).mul_left _

public theorem childArea_sum :
    HasSum childArea ((∑' U, treeArea U)-(∑' U, localArea U)) := by
  have a : Summable childArea := by
    apply (summable_prod_of_nonneg (f:=childArea)
      (fun _ ↦ mul_nonneg Real.pi_pos.le (value_ge _))).mpr
    exact ⟨fun U ↦ (childArea_of U).summable,
      (treeArea_sum.sub localArea_sum).congr fun U ↦ (childArea_of U).tsum_eq.symm⟩
  apply a.hasSum_iff.mpr
  rw [a.tsum_prod]
  exact (((treeArea_sum.hasSum.sub localArea_sum.hasSum).congr_fun
    (fun U ↦ (childArea_of U).tsum_eq))).tsum_eq

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
