module

public import MandelbrotArea.RadialSumCandidateTableArea
public import MandelbrotArea.RadialSumCandidateOddPositive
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
# Positive cancellation outside period four forced by the two proposed sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

open Candidate.Parity

@[expose] public def exceptFour (n : ℕ) := if n = 4 then 0 else Affine.balance n

public theorem remaining :
    HasSum exceptFour ((∑' U, Affine.correction U) - Affine.balance 4) := by
  refine (Affine.balance_total.sub (hasSum_ite_eq 4 (Affine.balance 4))).congr_fun ?_
  intro n
  by_cases e : n = 4
  · simp [exceptFour,e]
  simp [exceptFour,e]

public theorem other_if_window (h : Fits (volume.real attracting)) :
    0.00004230874216 < ∑' n, exceptFour n := by
  rw [remaining.tsum_eq]
  linarith only [fourth_deficit,(correction_bounds h).2]

public theorem other_if_shift
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial) :
    0.00004231204718 < ∑' n, exceptFour n := by
  rw [remaining.tsum_eq,(Candidate.criterion.mp h).tsum_eq]
  linarith only [fourth_deficit,target_bounds.1]

public theorem other_if_odd
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial) :
    0.00004231189402 < ∑' n, exceptFour n := by
  rw [remaining.tsum_eq,(Parity.criterion.mp h).tsum_eq]
  linarith only [fourth_deficit,odd_target_bounds.1]

public theorem tail_if_window (h : Fits (volume.real attracting)) :
    0.00167753234216 < ∑' n, Affine.balance (n+5) := by
  have t : HasSum (fun n ↦ Affine.balance (n+4)) Cubic.later :=
    Affine.balance_later.summable.hasSum
  rw [← hasSum_nat_add_iff' 1] at t
  have b : HasSum (fun n ↦ Affine.balance (n+5)) (Cubic.later - Affine.balance 4) := by
    simpa [Nat.add_assoc] using t
  rw [b.tsum_eq]
  linarith only [fourth_deficit,(Cubic.later_bounds_if_fits h).1]

public theorem tail_if_shift (h : Cubic.Matches) :
    0.00167753565264 < ∑' n, Affine.balance (n+5) := by
  rw [(Four.test.mp h).tsum_eq]
  linarith only [fourth_deficit,Cubic.later_target.1]

public theorem profile_tail_if_odd
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial) :
    0.00203338544308 < ∑' n, discrepancy (n+5) := by
  rw [(Four.test_odd.mp h).tsum_eq]
  linarith only [fourth_deficit,discrepancy_three.2]

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
