module

public import MandelbrotArea.RadialSumCandidateFourArea
public import MandelbrotArea.RadialSumCandidateFourIncoming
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
# A second signed obstruction and the cancellation forced above period four
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

open Candidate.Parity

public theorem defect : Affine.balance 4 ≤ -0.0001085252*π := by
  rw [balance]
  linarith [area]

public theorem negative : Affine.balance 4 < -0.00034094197104936 := by
  linarith [defect,Real.pi_gt_d20]

public theorem even_obstruction (m : ℕ) : Affine.balance 4 ≠ profile 2 m 4 := by
  rw [profile,ite_eq_right (by decide)]
  linarith [negative]

public theorem test :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial ↔
      HasSum (fun n ↦ Affine.balance (n+5)) (target - Affine.balance 3 - Affine.balance 4) := by
  rw [Cubic.later_iff,← hasSum_nat_add_iff' 1]
  simp [Nat.add_assoc]

public theorem test_odd :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
      HasSum (fun n ↦ discrepancy (n+5)) (-discrepancy 3 - Affine.balance 4) := by
  have v : discrepancy 4 = Affine.balance 4 := by
    rw [discrepancy,profile,ite_eq_right (by decide),sub_zero]
  rw [tail_iff,← hasSum_nat_add_iff' 1]
  simp [Nat.add_assoc,v]

public theorem required (h : Cubic.Matches) :
    0.00088155208152909 < ∑' n, Affine.balance (n+5) := by
  rw [(test.mp h).tsum_eq]
  linarith [negative,Cubic.later_target.1]

public theorem required_odd
    (h : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial) :
    0.00123740187196443 < ∑' n, discrepancy (n+5) := by
  rw [(test_odd.mp h).tsum_eq]
  linarith [negative,discrepancy_three.2]

public theorem required_if_fits (h : Fits (volume.real attracting)) :
    0.00088154877 < ∑' n, Affine.balance (n+5) := by
  have t : HasSum (fun n ↦ Affine.balance (n+4)) Cubic.later :=
    Affine.balance_later.summable.hasSum
  rw [← hasSum_nat_add_iff' 1] at t
  have b : HasSum (fun n ↦ Affine.balance (n+5)) (Cubic.later - Affine.balance 4) := by
    simpa [Nat.add_assoc] using t
  rw [b.tsum_eq]
  linarith [negative,(Cubic.later_bounds_if_fits h).1]

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
