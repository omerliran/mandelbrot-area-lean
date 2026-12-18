module

public import MandelbrotArea.RadialSumAbsolute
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
# Upper and lower estimates for absolutely summed interactions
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

@[expose] public def raw (t : Mode) := ∑' U, cost t U

@[expose] public def projected (t : Mode) := ∑' U, ‖entry t U‖

@[expose] public def totalVariation (t : Mode) := ∑' U, ‖paired U t‖

public lemma variation_nonneg (t : Mode) : 0 ≤ totalVariation t :=
  tsum_nonneg fun _ ↦ norm_nonneg _

public lemma raw_nonneg (t : Mode) : 0 ≤ raw t := tsum_nonneg (cost_nonneg t)

public lemma projected_nonneg (t : Mode) : 0 ≤ projected t :=
  tsum_nonneg fun _ ↦ norm_nonneg _

public lemma projected_le (t : Mode) : projected t ≤ raw t :=
  (entries t).summable.norm.tsum_le_tsum (entry_le t) (costs t)

public lemma local_abs (t : Mode) :
    HasSum (fun U ↦ ‖(diag t - 1) * entry t U‖) ((1-diag t)*projected t) := by
  refine ((entries t).summable.norm.hasSum.mul_left (1-diag t)).congr_fun fun U ↦ ?_
  rw [norm_mul,Real.norm_of_nonpos (sub_nonpos.mpr (diag_range t).2),neg_sub]

public theorem variation_le (t : Mode) :
    totalVariation t ≤ (1+factor)*raw t := by
  have e := hasSum_le (fun U ↦ norm_sub_le ((diag t-1)*entry t U) (incomingPart t U))
    (transmission t).summable.norm.hasSum
    ((local_abs t).add (incoming_total t).summable.norm.hasSum)
  have b : (1-diag t)*projected t ≤ raw t := by
    apply le_trans _ (projected_le t)
    exact mul_le_of_le_one_left (projected_nonneg t) (by linarith [(diag_range t).1])
  change totalVariation t ≤ (1-diag t)*projected t + (∑' U, ‖incomingPart t U‖) at e
  have p := incoming_abs t
  change _ ≤ raw t*factor at p
  linarith only [e,b,p]

public theorem projected_le_variation (t : Mode) :
    projected t ≤ 2*totalVariation t + 2*factor*raw t +
      if t = (0,0) then projected (0,0) else 0 := by
  have b : 0 ≤ factor := weights.nonneg weight_nonnegative
  by_cases h : t = (0,0)
  · rw [ite_eq_left h,← h]
    linarith [variation_nonneg t,mul_nonneg b (raw_nonneg t)]
  rw [ite_eq_right h,add_zero]
  have a (U : ↑components) :
      ‖(diag t-1)*entry t U‖ ≤ ‖paired U t‖ + ‖incomingPart t U‖ := by
    simpa [paired] using norm_add_le (paired U t) (incomingPart t U)
  have e := hasSum_le a (local_abs t) ((transmission t).summable.norm.hasSum.add
    (incoming_total t).summable.norm.hasSum)
  change (1-diag t)*projected t ≤ totalVariation t + (∑' U, ‖incomingPart t U‖) at e
  have p := incoming_abs t
  change _ ≤ raw t*factor at p
  linarith only [e,p,mul_le_mul_of_nonneg_right (diag_drop t h) (projected_nonneg t)]

end Affine

end
end MandelbrotArea.Periods.RadialSum
