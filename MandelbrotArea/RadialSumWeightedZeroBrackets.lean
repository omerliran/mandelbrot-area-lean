module

public import MandelbrotArea.RadialSumWeightedZeroEnvelope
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
# Rational sign witnesses bracketing both roots
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros
open Candidate.Parity

public theorem base_bound : 0.0801898905288 < π*oddBase ∧ π*oddBase < 0.0801898905290 := by
  have p : 0 < oddBase := by linarith [odd_base_bounds.1]
  have h := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le p.le (by norm_num)
  have k := mul_le_mul Real.pi_gt_d20.le odd_base_bounds.1.le (by norm_num) Real.pi_pos.le
  constructor <;> linarith only [h,k]

public theorem fixed_bound :
    0.096754603299598 < π/(30*fourth) ∧ π/(30*fourth) < 0.0967546032995995 := by
  have := Affine.positive
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d20,Candidate.fourth_bounds.2]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [Real.pi_lt_d20,Candidate.fourth_bounds.1]

public theorem multiplier (b : t ∈ Icc (-1 : ℝ) 1) : 0 < 1-oddWeight-t*rate t := by
  have h : 0 < 1+oddWeight := by linarith only [odd_weight_bounds.1]
  have u := b.2
  have d : 0 < 8-t := by linarith
  have r : rate t < 1/10 := by
    rw [rate,div_lt_iff₀ (by positivity)]
    linarith only [u,odd_weight_bounds.2]
  have a : 0 < rate t := by rw [rate]; positivity
  linarith only [mul_le_of_le_one_left a.le u,r,odd_weight_bounds.2]

public theorem at0 (v : volume.real attracting ≤ 1.5065918956) :
    value C (-0.659992) < 0 := by
  have b : (-0.659992) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have e := high b
  norm_num [model] at e
  have w : value X (-0.659992) ≤ (-0.0455807991776) := by
    linarith only [e,v,Real.pi_gt_d20]
  have p := mul_le_mul_of_nonneg_left w (multiplier b).le
  rw [formula b]
  norm_num [rate] at p ⊢
  linarith only [p,odd_weight_bounds.1,odd_weight_bounds.2,odd_pi_bounds.1,odd_pi_bounds.2,
    base_bound.1,base_bound.2,fixed_bound.1,fixed_bound.2,Real.pi_gt_d20,Real.pi_lt_d20]

public theorem at1 (v : volume.real attracting ≤ 1.5065918956) :
    0 < value C (-0.413843) := by
  have b : (-0.413843) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have e := low b
  norm_num [model,min_def] at e
  have w : 0.0001059935592 ≤ value X (-0.413843) := by
    linarith only [e,v,Real.pi_gt_d20]
  have p := mul_le_mul_of_nonneg_left w (multiplier b).le
  rw [formula b]
  norm_num [rate] at p ⊢
  linarith only [p,odd_weight_bounds.1,odd_weight_bounds.2,odd_pi_bounds.1,odd_pi_bounds.2,
    base_bound.1,base_bound.2,fixed_bound.1,fixed_bound.2,Real.pi_gt_d20,Real.pi_lt_d20]

public theorem at2 :
    0 < value C 0.333266 := by
  have b : 0.333266 ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have e := low b
  norm_num [model,min_def] at e
  have w : 0.1571120800713 ≤ value X 0.333266 := by
    linarith only [e]
  have p := mul_le_mul_of_nonneg_left w (multiplier b).le
  rw [formula b]
  norm_num [rate] at p ⊢
  linarith only [p,odd_weight_bounds.1,odd_weight_bounds.2,odd_pi_bounds.1,odd_pi_bounds.2,
    base_bound.1,base_bound.2,fixed_bound.1,fixed_bound.2,Real.pi_gt_d20,Real.pi_lt_d20]

public theorem at3 (v : volume.real attracting ≤ 1.5065918956) :
    value C 0.477553 < 0 := by
  have b : 0.477553 ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have e := high b
  norm_num [model] at e
  have w : value X 0.477553 ≤ 0.1913779125795 := by
    linarith only [e,v,Real.pi_gt_d20]
  have p := mul_le_mul_of_nonneg_left w (multiplier b).le
  rw [formula b]
  norm_num [rate] at p ⊢
  linarith only [p,odd_weight_bounds.1,odd_weight_bounds.2,odd_pi_bounds.1,odd_pi_bounds.2,
    base_bound.1,base_bound.2,fixed_bound.1,fixed_bound.2,Real.pi_gt_d20,Real.pi_lt_d20]

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
