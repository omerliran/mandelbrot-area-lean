module

public import MandelbrotArea.RadialSumTangent
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
/-!
# Summing the inherited part over every satellite edge
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

public theorem component_total :
    HasSum (fun U : ↑components ↦ volume.real U.val) (volume.real attracting) := by
  have n : (∑' U : ↑components, volume U.val) ≠ ⊤ :=
    component_sum.symm ▸ measure_ne_top_of_subset all_subset Interior.finite_M
  rw [measureReal_def,← component_sum,ENNReal.tsum_toReal_eq (fun U ↦
    measure_ne_top_of_subset (component_sub U) Interior.finite_M)]
  exact (ENNReal.summable_toReal n).hasSum

@[expose] public def rest (U : ↑components) :=
  if U = first then 0 else volume.real U.val

public theorem rest_total : HasSum rest (volume.real attracting - 3*π/8) := by
  refine (component_total.sub (hasSum_ite_eq first (3*π/8))).congr_fun ?_
  intro U
  by_cases h : U = first
  · subst U
    simp [rest,first_area]
  · simp [rest,h]

/-- An affine parent transmits its area times the fourth-power weight.
For the main cardioid the exact derivative at the angle enters instead. -/
@[expose] public def along (e : Edge) : ℝ :=
  if e.1 = first then linearArea (target e) 1 else volume.real e.1.val * weight e.2

private lemma cross {f : ↑components → ℝ} {g : Turn → ℝ}
    (a : HasSum f x) (b : HasSum g y) : HasSum (fun e : Edge ↦ f e.1 * g e.2) (x*y) :=
  a.mul b (summable_mul_of_summable_norm a.summable.norm b.summable.norm)

public theorem along_total :
    HasSum along ((volume.real attracting - 3*π/8) * factor + π*base) := by
  have u := cross rest_total weights
  have b := hasSum_ite_eq first (1:ℝ)
  have t := cross b first_children
  rw [one_mul] at t
  refine (u.add t).congr_fun ?_
  rintro ⟨U,w⟩
  by_cases h : U = first
  · subst U
    simp [along,rest]
  · simp [along,rest,h]

/-- A satellite receives exactly one term. The other components receive zero. -/
@[expose] public def inherited : ↑components → ℝ :=
  Function.extend target along (fun _ ↦ 0)

public lemma inherited_zero (h : U ∉ range target) : inherited U = 0 :=
  Function.extend_apply' _ _ _ h

public lemma inherited_edge (e : Edge) : inherited (target e) = along e :=
  distinct.extend_apply _ _ _

public theorem inherited_total :
    HasSum inherited ((volume.real attracting - 3*π/8) * factor + π*base) :=
  (distinct.hasSum_iff (f:=inherited) (fun _ h ↦ inherited_zero h)).mp
    (along_total.congr_fun inherited_edge)

end Affine

end
end MandelbrotArea.Periods.RadialSum
