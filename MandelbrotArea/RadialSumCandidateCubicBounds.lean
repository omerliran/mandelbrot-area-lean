module

public import MandelbrotArea.RadialSumCandidateCubicMass
public import MandelbrotArea.RadialSumCandidateBalance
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
# A certified numerical test of the candidate from period four onward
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

public theorem bounds :
    0.0565424181276813819355 < Periods.area 3 ∧
      Periods.area 3 < 0.0565424181276813819425 := by
  obtain ⟨t,⟨l,u⟩,p⟩ := anchor
  have s := partial_area p 18
  have a : 0 < t := by linarith
  have b : 0 ≤ (collect quad 18:ℝ) := by rw [certificate.1]; norm_num
  have c : 0 ≤ (collect lin 18:ℝ) := by rw [certificate.2.1]; norm_num
  have v : 0 < (scale 18:ℝ)^2 := by rw [← Nat.cast_pow,certificate.2.2]; norm_num
  have r : ∀ (x y : ℝ), 0 ≤ x → x ≤ y →
      ∀ (m n : ℝ), 0 ≤ m → m ≤ n →
        m*((collect quad 18:ℝ)*(x^2+10)+(collect lin 18:ℝ)*x) ≤
          n*((collect quad 18:ℝ)*(y^2+10)+(collect lin 18:ℝ)*y) := by
    intro x y hx hy m n hm hn
    have hn0 := hm.trans hn
    gcongr
  have q := r _ _ (by norm_num) l _ _ (by norm_num) Real.pi_gt_d20.le
  have w := r _ _ a.le u _ _ Real.pi_pos.le Real.pi_lt_d20.le
  rw [← s] at q w
  have low : 0.0565424181276813819355 < Label.partialArea 18 := by
    apply lt_of_mul_lt_mul_left _ v.le
    refine lt_of_lt_of_le ?_ q
    rw [← Nat.cast_pow,certificate.1,certificate.2.1,certificate.2.2]
    norm_num
  have high : Label.partialArea 18 < 0.056542418127681381935702 := by
    apply lt_of_mul_lt_mul_left _ v.le
    refine lt_of_le_of_lt w ?_
    rw [← Nat.cast_pow,certificate.1,certificate.2.1,certificate.2.2]
    norm_num
  have h := Label.certified 18
  constructor <;> linarith [h.1,h.2,Real.pi_lt_d20]

public theorem defect :
    -0.0016352236054629372955 < Affine.balance 3 ∧
      Affine.balance 3 < -0.0016352236054629372882 := by
  rw [Affine.balance,Affine.three_correction,← third_eq]
  constructor <;> linarith [bounds.1,bounds.2,Real.pi_lt_d20,Real.pi_gt_d20]

public theorem later_iff :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial ↔
      HasSum (fun n ↦ Affine.balance (n+4)) (target - Affine.balance 3) := by
  rw [criterion,Affine.correction_total.summable.hasSum_iff,
    Affine.balance_later.summable.hasSum_iff,Affine.balance_later.tsum_eq]
  simp [Affine.balance,Affine.three_correction]

public theorem later_target :
    0.0005406101104797349708 < target - Affine.balance 3 ∧
      target - Affine.balance 3 < 0.0005406101104797349783 := by
  constructor <;> linarith [defect.1,defect.2,target_bounds.1,target_bounds.2]

end Candidate.Cubic

end
end MandelbrotArea.Periods.RadialSum
