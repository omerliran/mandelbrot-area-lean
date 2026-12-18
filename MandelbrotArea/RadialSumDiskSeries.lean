module

public import MandelbrotArea.RadialSumDiskAverage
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
# Absolute Cauchy expansion up to the first possible positive product
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

public theorem absolutely (t : q.Prime) (e : ‖b‖*rate q < 1) :
    Summable (uncurry (Inner.term q b)) := by
  have := rate_pos t.pos
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have h (m n : ℕ) : ‖uncurry (Inner.term q b) (m,n)‖ =
      ‖b‖^m * ‖channelAt q n (Inner.power m)‖ := by rw [uncurry_apply_pair,Inner.term,norm_mul,norm_pow]
  constructor
  · intro m
    simp only [h]
    exact (Inner.summable t _).norm.mul_left _
  simp only [h,tsum_mul_left]
  have i : ‖‖b‖*rate q‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact e
  have v := (summable_pow_mul_geometric_of_norm_lt_one 10 i).mul_left (904*π)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ norm_nonneg _)) (fun m ↦ ?_) v
  refine (mul_le_mul_of_nonneg_left (sum_bound t m) (by positivity : 0 ≤ ‖b‖^m)).trans_eq ?_
  rw [mul_pow]
  ring

public theorem series (t : q.Prime) (e : ‖b‖*rate q < 1) :
    HasSum (fun m ↦ b^m * Deform.test q (Inner.power m)) (-transform q b) := by
  have y : -transform q b = Deform.test q (Inner.cauchy b) := by
    rw [transform,show Inner.cauchy b = fun x ↦ (-1:ℂ)*(b-x)⁻¹ by
      funext x;rw [Inner.cauchy,← neg_sub b x,inv_neg,neg_one_mul],scalar_test,neg_one_mul]
  rw [y]
  have v := absolutely t e
  have i := v.tsum_comm
  simp_rw [fun n ↦ (channel_series t e n).tsum_eq] at i
  have l : HasSum (fun m ↦ ∑' n, Inner.term q b m n)
      (∑' n, channelAt q n (Inner.cauchy b)) := v.prod.hasSum_iff.mpr i.symm
  refine (l.mul_left (30/(π:ℂ)^2 * (q:ℂ)^2)).congr_fun fun m ↦ ?_
  simp only [Deform.test,Inner.term,tsum_mul_left]
  ring

public theorem series_offset (t : q.Prime) (e : ‖b‖*rate q < 1) :
    HasSum (fun m ↦ b^(q+m) * Deform.test q (Inner.power (q+m))) (-transform q b) := by
  have u := (hasSum_nat_add_iff' q).mpr (series t e)
  rw [Finset.sum_eq_zero (fun _ h ↦ by rw [Inner.gap t (Finset.mem_range.mp h),mul_zero]),sub_zero] at u
  exact u.congr_fun fun _ ↦ by rw [add_comm]

public theorem shifted_sum (t : q.Prime) (e : ‖b‖*rate q < 1) :
    HasSum (fun m ↦ b^m * Deform.test q (Inner.power (q+m))) (Inner.shifted q b) := by
  apply Summable.hasSum
  by_cases h : b = 0
  · subst b
    exact summable_of_ne_finset_zero (s:={0}) fun m a ↦ by
      rw [zero_pow (mt Finset.mem_singleton.mpr a),zero_mul]
  refine ((series_offset t e).summable.mul_left ((b^q)⁻¹)).congr fun m ↦ ?_
  rw [pow_add,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ h)]

public theorem transform_eq (t : q.Prime) (e : ‖b‖*rate q < 1) :
    -transform q b = b^q * Inner.shifted q b := by
  refine (series_offset t e).unique (((shifted_sum t e).mul_left _).congr_fun fun _ ↦ ?_)
  rw [pow_add,mul_assoc]

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
