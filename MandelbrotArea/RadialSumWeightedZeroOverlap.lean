module

public import MandelbrotArea.RadialSumWeightedZeroSeries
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
# A sufficient test for strict quadratic dominance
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

/-- Omit the quadratic coefficient. -/
@[expose] public def away (k : ℕ) := C k - if k = 2 then C 2 else 0

@[expose] public def overlap (k : ℕ) :=
  (P k + N k - |away k| - (if k = 2 then C 2 else 0))/2

public theorem remainder : Summable away :=
  (corrections.sub (hasSum_ite_eq 2 (C 2))).summable

public theorem overlap_sum :
    HasSum overlap (((1-oddWeight)*(volume.real attracting-3*π/8) + feed 0 1 -
       (∑' k, |away k|) - C 2)/2) :=
  (((positive_sum.add negative_sum).sub remainder.abs.hasSum).sub
    (hasSum_ite_eq 2 (C 2))).div_const _

public theorem middle : overlap 2 = N 2 := by
  simp only [overlap,away,ite_true,sub_self,abs_zero,decompose]
  ring

public theorem common (a : x ≤ P k) (b : x ≤ N k) : x ≤ overlap k := by
  by_cases h : k = 2
  · subst k; rwa [middle]
  simp only [overlap,away,ite_eq_right h,sub_zero,decompose]
  rcases le_total 0 (P k-N k) with z|z
  · rw [abs_of_nonneg z]
    linarith
  rw [abs_of_nonpos z]
  linarith

public theorem limit (h : volume.real attracting ≤ 1.50714139) :
    (1-oddWeight)*(volume.real attracting-3*π/8) + feed 0 1 < 2 * 0.3173090967 := by
  have n : 0 ≤ volume.real attracting-3*π/8 := by
    linarith only [Band.attracting_floor,Real.pi_lt_d20]
  have f := mul_le_mul (sub_le_sub_left odd_weight_bounds.1.le 1)
    (show volume.real attracting-3*π/8 ≤ 1.50714139-3*3.14159265358979/8 by
      linarith only [h,Real.pi_gt_d20]) n (by norm_num)
  have j := mul_le_mul (add_le_add_right odd_weight_bounds.2.le 1)
    (show volume.real attracting-3*π/8+π/2 ≤ 1.50714139+3.14159265358980/8 by
      linarith only [h,Real.pi_lt_d20]) (by positivity) (by norm_num)
  have b : 0 < oddBase := by linarith [odd_base_bounds.1]
  have d := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le b.le (by norm_num)
  have v : π/(30*Affine.fourth) < 0.0967546032995995 := by
    have := Affine.positive
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Real.pi_lt_d20,Candidate.fourth_bounds.1]
  rw [evaluated]
  linarith only [f,j,d,v]

public theorem sufficient (h : volume.real attracting ≤ 1.50714139)
    (a : 0.3173090967 ≤ ∑ k ∈ Finset.range 9, overlap k) :
    (∑' k, |away k|) < -C 2 := by
  have m := overlap_sum.summable.sum_le_tsum (Finset.range 9)
    (fun k _ ↦ common (positive_nonneg k) (negative_nonneg k))
  rw [overlap_sum.tsum_eq] at m
  linarith only [m,limit h,a]

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
