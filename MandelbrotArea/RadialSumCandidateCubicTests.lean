module

public import MandelbrotArea.RadialSumCandidateCubicBounds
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
# Necessary arithmetic conditions on the tail of the candidate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Cubic

open Three Reversion

@[expose] public def later := ∑' n, Affine.balance (n+4)
@[expose] public def Matches := (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial

public theorem remaining (h : Matches) :
    0.0005406101104797349708 < later ∧ later < 0.0005406101104797349783 := by
  rw [later,(later_iff.mp h).tsum_eq]
  exact later_target

public theorem later_rational (h : Matches) {p q : ℤ} (hq : 0 < q)
    (r : later = (p:ℝ)/q) : 40953553348 ≤ q := by
  apply farey (a:=21399328) (b:=39583662209) (c:=740577) (d:=1369891139) (p:=p)
    (by decide) (by decide) hq (by decide)
  · rw [← r]
    exact lt_trans (by norm_num) (remaining h).1
  · rw [← r]
    exact lt_trans (remaining h).2 (by norm_num)

public theorem later_pi (h : Matches) {p q : ℤ} (hq : 0 < q)
    (r : later = π*((p:ℝ)/q)) : 19549609717 ≤ q := by
  apply farey (a:=225224) (b:=1308821367) (c:=3138903) (d:=18240788350) (p:=p)
    (by decide) (by decide) hq (by decide)
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [← r]
    push_cast
    linarith [Real.pi_lt_d20,(remaining h).1]
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [← r]
    push_cast
    linarith [Real.pi_gt_d20,(remaining h).2]

public theorem later_ratio (h : Matches) {p q : ℤ} (hq : 0 < q)
    (r : later = -Affine.balance 3*((p:ℝ)/q)) : 497479834 ≤ q := by
  have t : 0 ≤ -Affine.balance 3 := by linarith [defect.2]
  apply farey (a:=32830504) (b:=99304867) (c:=131637907) (d:=398174967) (p:=p)
    (by decide) (by decide) hq (by decide)
  · refine lt_of_mul_lt_mul_left ?_ t
    rw [← r]
    push_cast
    linarith [defect.1,(remaining h).1]
  · refine lt_of_mul_lt_mul_left ?_ t
    rw [← r]
    push_cast
    linarith [defect.2,(remaining h).2]

public theorem later_bounds_if_fits (h : Fits (volume.real attracting)) :
    0.00054060680 < later ∧ later < 0.00054061642 := by
  have e : later = (∑' U, Affine.correction U) - Affine.balance 3 := by
    rw [later,Affine.balance_later.tsum_eq,Affine.balance,Affine.three_correction]
  rw [e]
  constructor <;> linarith [defect.1,defect.2,(correction_bounds h).1,(correction_bounds h).2]

end Candidate.Cubic

end
end MandelbrotArea.Periods.RadialSum
