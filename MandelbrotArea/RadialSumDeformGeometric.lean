module

public import MandelbrotArea.RadialSumDeformSeriesBound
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
# Expansion of the rational test inside the centered chart projection
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Real (circleAverage)
variable {v : ℂ}

public lemma positive_mean (j : ℕ) (u : 0 < p) (b : Inside a) (h : ‖v‖ = 1) :
    mean p (·^j) a v = positiveTerm j p 1 (argument a v) := by
  simpa only [kernel,RadialSum.average,Finset.sum_range_one,pow_zero,one_mul,Nat.cast_one,div_one]
    using positive_kernel j b h u one_pos

public lemma mean_cont (j : ℕ) (u : 0 < p) (b : Inside a) :
    ContinuousOn (mean p (·^j) a) (Metric.sphere 0 1) := by
  have f : Continuous (fun v ↦ positiveTerm j p 1 (argument a v)) := by
    unfold positiveTerm argument
    fun_prop
  exact f.continuousOn.congr fun _ e ↦ positive_mean j u b (mem_sphere_zero_iff_norm.mp e)

public lemma mean_bound (m : ℕ) (u : 0 < p) (b : Inside a) (h : ‖v‖ = 1) :
    ‖speed q z^m * mean p (·^(q+m-1)) a v‖ ≤ allowance q z m := by
  rw [allowance,norm_mul,norm_pow,positive_mean _ u b h]
  refine mul_le_mul_of_nonneg_left ((positive_bound u (argument_inside b h).2 _ _).trans ?_)
    (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (length_bound' _) Real.pi_pos.le) (by unfold cost; positivity)

public theorem geometric_base (t : Wide q z) (u : 0 < p) (b : Inside a) :
    baseline p (resolvent q z) a = 0 := by
  let F := fun (m : ℕ) v ↦ speed q z^m * mean p (·^(q+m-1)) a v
  have i (m : ℕ) : ContinuousOn (F m) (Metric.sphere 0 1) :=
    continuousOn_const.mul (mean_cont _ u b)
  have l (m : ℕ) (v : ℂ) (e : ‖v‖ = 1) : ‖F m v‖ ≤ allowance q z m :=
    mean_bound m u b e
  have d (v : ℂ) (e : ‖v‖ = 1) :
      HasSum (fun m ↦ F m v) (mean p (resolvent q z) a v) :=
    mean_geometric t _ b e
  have h : ContinuousOn (mean p (resolvent q z) a) (Metric.sphere 0 1) :=
    (continuousOn_tsum i (allowance_sum t) (fun m _ e ↦ l m _ (mem_sphere_zero_iff_norm.mp e))).congr
      fun _ e ↦ (d _ (mem_sphere_zero_iff_norm.mp e)).tsum_eq.symm
  refine (integrate_series (allowance_sum t) i h d l).unique (hasSum_zero.congr_fun fun m ↦ ?_)
  change circleAverage (fun v ↦ speed q z^m • mean p (·^(q+m-1)) a v) 0 1 = 0
  rw [Real.circleAverage_fun_smul,← baseline,positive_base _ _ b,smul_zero]

public theorem geometric_kernel (t : Wide q z) (p : ℕ) (b : Inside a) (l : 0 < d) :
    HasSum (fun m : ℕ ↦ speed q z^m * kernel p d (·^(q+m-1)) a 1)
      (kernel p d (resolvent q z) a 1) := by
  have v (i : ℕ) (_ : i ∈ Finset.range d) :=
    mean_geometric t p b (unit l i)
  simp only [kernel,RadialSum.average,mul_one]
  refine ((hasSum_sum v).div_const (d:ℂ)).congr_fun fun m ↦ ?_
  rw [← mul_div_assoc,Finset.mul_sum]

public theorem geometric_moment (t : Wide q z) (n : ℕ) (b : Inside a) :
    HasSum (fun m : ℕ ↦ speed q z^m * moment n (·^(q+m-1)) a 1)
      (moment n (resolvent q z) a 1) := by
  have v (p : ℕ) (e : p ∈ n.divisors) := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
      (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have l (p : ℕ) (e : p ∈ n.divisors) :=
    (geometric_kernel t p (b.pow p) (v p e)).mul_left (Rotation.coefficient p (n/p))
  rw [moment,Finset.sum_congr rfl (fun p e ↦ by rw [one_pow,
    geometric_base t (divisor_pos e) (b.pow p),sub_zero])]
  refine (hasSum_sum l).congr_fun fun m ↦ ?_
  rw [moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [one_pow,positive_base _ _ (b.pow p),
    sub_zero,mul_left_comm]

public theorem geometric_channel (t : Wide q z) (n : ℕ) :
    HasSum (fun m ↦ pairTerm q z m n) (channelAt q n (resolvent q z)) := by
  by_cases e : q ∣ n
  · simp only [pairTerm,channelAt,ite_eq_left e]
    exact geometric_moment t n (radius_inside t.1)
  simp only [pairTerm,channelAt,ite_eq_right e,mul_zero]
  exact hasSum_zero

public theorem geometric_test (t : Wide q z) :
    HasSum (fun m : ℕ ↦ speed q z^m * test q (·^(q+m-1)))
      (test q (resolvent q z)) := by
  have v := absolutely t
  have y := v.tsum_comm
  simp_rw [fun n ↦ (geometric_channel t n).tsum_eq] at y
  have e : HasSum (fun m ↦ ∑' n, pairTerm q z m n)
      (∑' n, channelAt q n (resolvent q z)) := v.prod.hasSum_iff.mpr y.symm
  refine (e.mul_left (30/(π:ℂ)^2 * (q:ℂ)^2)).congr_fun fun m ↦ ?_
  simp only [test,pairTerm,tsum_mul_left]
  ring

public theorem generating_eq (t : Wide q z) :
    generating q z = (π:ℂ)/30 * (q:ℂ)^3 * 4^q * test q (resolvent q z) := by
  refine (((geometric_test t).mul_left ((π:ℂ)/30 * (q:ℂ)^3 * 4^q)).congr_fun
    (g:=fun m ↦ scaledMoment m q * z^m) ?_).tsum_eq
  intro m
  rw [scaledMoment,speed,div_pow,← pow_mul]
  ring

public theorem resolvent_limit (z : ℂ) :
    Tendsto (fun n ↦ (π:ℂ)/30 * (prime n:ℂ)^3 * 4^(prime n) *
      test (prime n) (resolvent (prime n) z)) atTop
      (𝓝 (Complex.regularizedHGFun 0 {1} z - 2)) := by
  refine (generating_limit z).congr' ?_
  filter_upwards [prime_tendsto.eventually (wide_eventual z)] with _ h
  exact generating_eq h

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
