module

public import MandelbrotArea.RadialSumMovingAverage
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A single projected Green integral of fixed degree for each exact period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Moving

open Susceptibility
open Lauricella (K)

open scoped Classical
open Real (circleAverage)

public theorem period_integral (t : 0 < p) :
    circleAverage (value p) 0 1 = (area p : ℂ) := by
  have u : value p =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun w ↦ ∑ u : Node p, flux (extended u.val) w) := by
    rw [abs_one]
    filter_upwards [self_mem_codiscreteWithin _,generic p] with w a h
    exact value_eq t (mem_sphere_zero_iff_norm.mp a).le h
  have c (u : Node p) (_ : u ∈ Finset.univ) := (flux_cont u.val).circleIntegrable zero_le_one
  rw [Real.circleAverage_congr_codiscreteWithin u one_ne_zero, Real.circleAverage_fun_sum c,
    Collar.area_block,Complex.ofReal_sum,← Finset.sum_attach (Collar.block p)]
  exact Finset.sum_congr rfl fun u _ ↦ flux_mean u.val

@[expose] public def integral (p : ℕ) :=
  if p = 0 then 0 else circleAverage (value p) 0 1

public theorem integral_eq (p : ℕ) : integral p = (area p : ℂ) := by
  by_cases e : p = 0
  · have v : Collar.block 0 = ∅ := by
      ext U
      simp [Collar.mem_block,(period_pos U).ne']
    rw [integral,ite_eq_left e,e,Collar.area_block,v,Finset.sum_empty,Complex.ofReal_zero]
  rw [integral,ite_eq_right e,period_integral (Nat.pos_of_ne_zero e)]

public theorem attracting_integral :
    HasSum integral (volume.real attracting : ℂ) := by
  have a := (contribution_total.prod_fiberwise per_period).mul_right π
  rw [div_mul_cancel₀ _ Real.pi_ne_zero] at a
  refine (Complex.hasSum_ofReal.mpr a).congr_fun fun p ↦ ?_
  rw [div_mul_cancel₀ _ Real.pi_ne_zero,integral_eq]

public theorem unweighted :
    HasSum (fun p ↦ -2 * integral p)
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  exact attracting_integral.mul_left _

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
