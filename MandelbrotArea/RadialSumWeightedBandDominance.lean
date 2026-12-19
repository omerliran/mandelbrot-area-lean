module

public import MandelbrotArea.RadialSumWeightedBandSums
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
# Separation of the first three dyadic coefficients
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
namespace Band
open Candidate.Parity

public theorem Estimates.starting (h : Estimates) (v : volume.real attracting ≤ 1.5065918956) :
    pieces 0 0 < 0.000401 ∧ -0.000217 < pieces 1 0 := by
  have M : oddPart < 0.083650675 := by
    linarith only [v,account,h.twice,h.eight,h.fourth,Real.pi_gt_d20]
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
  constructor
  · have t := mul_lt_mul_of_pos_left M a
    have s := mul_le_mul Real.pi_gt_d20.le odd_base_bounds.1.le (by norm_num) Real.pi_pos.le
    rw [pieces_zero le_rfl zero_le_one,start,oddSum]
    linarith only [s,t,odd_weight_bounds.1]
  have d := mul_lt_mul_of_pos_left M b
  have f := mul_lt_mul_of_pos_left h.twice a
  have j : π/(30*Affine.fourth) < 0.0967546032995995 := by
    have := Affine.positive
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Real.pi_lt_d20,Candidate.fourth_bounds.1]
  rw [coefficient 0,ite_eq_left rfl,input,odd_areas]
  linarith only [d,f,j,Real.pi_lt_d20,odd_pi_bounds.2,odd_weight_bounds.2]

public theorem Estimates.dominates (h : Estimates) (v : volume.real attracting ≤ 1.5065918956) :
    5*|pieces 1 0| < |pieces 2 0| ∧ |pieces 0 0|+3*|pieces 1 0| < |pieces 2 0| := by
  have g := h.one v
  have j := h.two v
  have a := h.starting v
  rw [abs_of_neg (show pieces 1 0 < 0 by linarith only [g]),
    abs_of_neg (show pieces 2 0 < 0 by linarith only [j]),
    abs_of_pos (show 0 < pieces 0 0 by linarith only [h.low,g])]
  constructor <;> linarith only [a.1,a.2,j]

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
