module

public import MandelbrotArea.RadialSumInnerBounds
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
# Taylor expansion of the interior Cauchy transform above the prime gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Inner

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open Product (particle)
variable {u v : ℂ}

public theorem absolutely (t : q.Prime) (e : ‖b‖*256 < 1) :
    Summable (uncurry (term q b)) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have h (m n : ℕ) : ‖uncurry (term q b) (m,n)‖ =
      ‖b‖^m * ‖channelAt q n (power m)‖ := by rw [uncurry_apply_pair,term,norm_mul,norm_pow]
  constructor
  · intro m
    simp only [h]
    exact (summable t _).norm.mul_left _
  simp only [h,tsum_mul_left]
  have i : ‖‖b‖*256‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact e
  have v := (summable_pow_mul_geometric_of_norm_lt_one 8 i).mul_left (104*π)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ norm_nonneg _)) (fun m ↦ ?_) v
  refine (mul_le_mul_of_nonneg_left (sum_bound t m) (by positivity : 0 ≤ ‖b‖^m)).trans_eq ?_
  rw [mul_pow]
  ring

public theorem series (t : q.Prime) (e : ‖b‖*256 < 1) :
    HasSum (fun m ↦ b^m * Deform.test q (power m)) (-transform q b) := by
  have y : -transform q b = Deform.test q (cauchy b) := by
    rw [transform,show cauchy b = fun x ↦ (-1:ℂ)*(b-x)⁻¹ by
      funext x;rw [cauchy,← neg_sub b x,inv_neg,neg_one_mul],scalar_test,neg_one_mul]
  rw [y]
  have v := absolutely t e
  have i := v.tsum_comm
  simp_rw [fun n ↦ (channel_series t e n).tsum_eq] at i
  have l : HasSum (fun m ↦ ∑' n, term q b m n)
      (∑' n, channelAt q n (cauchy b)) := v.prod.hasSum_iff.mpr i.symm
  refine (l.mul_left (30/(π:ℂ)^2 * (q:ℂ)^2)).congr_fun fun m ↦ ?_
  simp only [Deform.test,term,tsum_mul_left]
  ring

public theorem gap (t : q.Prime) (e : m < q) : Deform.test q (power m) = 0 := by
  have h := full_gap t (-((m+1:ℕ):ℤ)) (by omega) (by omega)
  change Deform.test q (fun x ↦ x⁻¹^(m+1)) = 0
  simpa only [zpow_neg,zpow_natCast,← inv_pow] using h

public theorem series_offset (t : q.Prime) (e : ‖b‖*256 < 1) :
    HasSum (fun m ↦ b^(q+m) * Deform.test q (power (q+m))) (-transform q b) := by
  have u := (hasSum_nat_add_iff' q).mpr (series t e)
  rw [Finset.sum_eq_zero (fun _ h ↦ by rw [gap t (Finset.mem_range.mp h),mul_zero]),sub_zero] at u
  exact u.congr_fun fun _ ↦ by rw [add_comm]

@[expose] public def shifted (q : ℕ) (b : ℂ) :=
  ∑' m, b^m * Deform.test q (power (q+m))

public theorem shifted_sum (t : q.Prime) (e : ‖b‖*256 < 1) :
    HasSum (fun m ↦ b^m * Deform.test q (power (q+m))) (shifted q b) := by
  apply Summable.hasSum
  by_cases h : b = 0
  · subst b
    exact summable_of_ne_finset_zero (s:={0}) fun m a ↦ by
      rw [zero_pow (mt Finset.mem_singleton.mpr a),zero_mul]
  refine ((series_offset t e).summable.mul_left ((b^q)⁻¹)).congr fun m ↦ ?_
  rw [pow_add,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ h)]

public theorem transform_eq (t : q.Prime) (e : ‖b‖*256 < 1) :
    -transform q b = b^q * shifted q b := by
  refine (series_offset t e).unique (((shifted_sum t e).mul_left _).congr_fun fun _ ↦ ?_)
  rw [pow_add,mul_assoc]

end TracePair.Inner

end
end MandelbrotArea.Periods.RadialSum
