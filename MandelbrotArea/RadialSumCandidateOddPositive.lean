module

public import MandelbrotArea.RadialSumCandidateOddGlobal
public import MandelbrotArea.RadialSumCandidateGridLowTotal
public import MandelbrotArea.RadialSumCandidateGridHighTotal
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
# A positive total correction from all odd periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

public theorem odd_certified : 0.08324550154712699 < oddPart := by
  obtain ⟨_,S,g,a⟩ := Grid.Blocks.low_packet
  obtain ⟨_,T,h,b⟩ := Grid.Blocks.high_packet
  have o : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro V i j
    have u : period V ≤ 17 := (g V i).2.1
    have v : 19 ≤ period V := (h V j).2.1
    omega
  have d : ∀ U ∈ S ∪ T, Grid.Chosen U := by
    intro U i
    rcases Finset.mem_union.mp i with m|m
    · exact (g U m).1
    exact (h U m).1
  have p := partial_odd d
  rw [Finset.sum_union o] at p
  rw [Grid.mass,Grid.H] at a b
  push_cast at a b
  linarith only [p,a,b,Cubic.bounds.1,Real.pi_gt_d20]

/-- The correction after summing every odd period is strictly positive. -/
public theorem odd_positive : 0.00001009379818 < oddSum := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b := mul_lt_mul_of_pos_left odd_certified a
  have t : 0 < oddBase := by linarith [odd_base_bounds.1]
  have c := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le t.le (by norm_num)
  rw [oddSum]
  linarith only [b,c,odd_weight_bounds.2]

public theorem odd_total_positive :
    0.00001009379818 < ∑' n, if 2 ∣ n then 0 else Affine.balance n := by
  rw [odd_balances.tsum_eq]
  exact odd_positive

public theorem even_window (h : Fits (volume.real attracting)) :
    (∑' n, if 2 ∣ n then Affine.balance n else 0) < -0.00110470098818 := by
  rw [even_balances.tsum_eq]
  linarith only [odd_positive,(correction_bounds h).1]

public theorem even_odd_target
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial) :
    (∑' n, if 2 ∣ n then Affine.balance n else 0) < -0.00110470744632 := by
  rw [even_balances.tsum_eq,(Parity.criterion.mp h).tsum_eq]
  linarith only [odd_positive,odd_target_bounds.2]

public theorem even_rational_target
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial) :
    (∑' n, if 2 ∣ n then Affine.balance n else 0) < -0.00110470729316 := by
  rw [even_balances.tsum_eq,(Candidate.criterion.mp h).tsum_eq]
  linarith only [odd_positive,target_bounds.2]

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
