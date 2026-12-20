module

public import MandelbrotArea.RadialSumQuadraticTotal
public import MandelbrotArea.RadialSumQuadraticTree
public import MandelbrotArea.RadialSumLinearPart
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
# A finite quadratic contribution to the unweighted sum and its exact correction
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

/-- Each non-main chart receives the total area predicted at its
unique incoming contact, or zero when there is no such contact. -/
@[expose] public def forecast : ↑components → ℝ :=
  Function.extend target childArea (fun _ ↦ 0)

public lemma forecast_zero (e : U ∉ range target) : forecast U = 0 :=
  Function.extend_apply' _ _ _ e

public lemma forecast_edge (e : Edge) : forecast (target e) = childArea e :=
  distinct.extend_apply _ _ _

public theorem forecast_sum :
    HasSum forecast ((∑' U, treeArea U)-(∑' U, localArea U)) :=
  (distinct.hasSum_iff (f:=forecast) (fun _ h ↦ forecast_zero h)).mp
    (childArea_sum.congr_fun forecast_edge)

@[expose] public def difference (U : ↑components) :=
  if U = first then 0 else treeArea U-forecast U

public lemma tail_main : tail first = 0 := by
  norm_num [tail,energy,main_chart,first_area,norm_div]
  ring

public theorem difference_total :
    HasSum difference ((∑' U, localArea U)-finitePart) := by
  have a := (treeArea_sum.hasSum.sub forecast_sum).sub (hasSum_ite_eq first finitePart)
  rw [sub_sub_cancel] at a
  refine a.congr_fun ?_
  intro U
  by_cases h : U = first
  · subst U
    simp [difference,treeArea,main_value,forecast_zero first_not_target]
  simp [difference,h]

/-- The area in orders three and higher at this chart, together
with the change in propagated quadratic area at its attachment. -/
@[expose] public def correction (U : ↑components) := tail U+difference U

public theorem correction_total :
    HasSum correction (volume.real attracting-finitePart) := by
  have a := (component_total.sub localArea_sum.hasSum).add difference_total
  rw [sub_add_sub_cancel] at a
  exact a

public theorem finite_part :
    volume.real attracting = finitePart + ∑' U, correction U := by
  rw [correction_total.tsum_eq,add_sub_cancel]

public theorem quadratic_model :
    HasSum (fun l : Path ↦ π*energy (march (chart first) l)) finitePart :=
  main_value ▸ model_area (chart first)

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((finitePart + ∑' U, correction U : ℝ) : ℂ) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  rw [y,← finite_part]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
