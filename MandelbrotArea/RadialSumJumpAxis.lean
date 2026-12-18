module

public import MandelbrotArea.RadialSumJumpWinding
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
# Exact evaluation of the positive-axis test divided by the chart product
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Jump

open Susceptibility Rotation Deform
open Real (circleAverage)
open Product (axis Positive particle)
variable {u v : ℂ}

public lemma marked_row (p : ℕ) (h : ‖v‖ = 1) (t : Inside a)
    (U : ↑components) (e : U ∈ Collar.block p) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      (∑ V ∈ Collar.block p, particle marked (a*z) U (extended V (v*(a*z)))) =
        if v = 1 then differential U (a*z) else 0 := by
  have b (V : ↑components) (l : V ∈ Collar.block p) :
      ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
        particle marked (a*z) U (extended V (v*(a*z))) =
          if V = U then (if v = 1 then differential U (a*z) else 0) else 0 := by
    by_cases d : U = V ∧ v = 1
    · obtain ⟨rfl,rfl⟩ := d
      filter_upwards [self_mem_codiscreteWithin _] with z u
      rw [one_mul,diagonal_marked _ (t.mul (Deform.inside (mem_sphere_zero_iff_norm.mp u))),
        ite_eq_left rfl,ite_eq_left rfl]
    filter_upwards [Deform.distinct ((Collar.mem_block.mp e).trans (Collar.mem_block.mp l).symm)
      h t d] with z u
    rw [particle,marked,axis,ite_eq_right u,zero_mul,mul_zero]
    split_ifs <;> tauto
  filter_upwards [(Finset.eventually_all _).mpr b] with z u
  rw [Finset.sum_congr rfl u,Finset.sum_ite_eq',ite_eq_left e]

public lemma marked_cont (U : ↑components) (t : Inside a) :
    ContinuousOn (fun w ↦ differential U (a*w)) (Metric.sphere 0 1) :=
  (inside_analytic U t).continuousOn.mono Metric.sphere_subset_closedBall

public theorem marked_mean (p : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    Deform.mean p marked a v = if v = 1 ∧ p=1 then (π:ℂ) else 0 := by
  have l : (fun z ↦ slice p v marked (a*z)) =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun z ↦ ∑ U ∈ Collar.block p, if v = 1 then differential U (a*z) else 0) := by
    rw [abs_one]
    filter_upwards [(Finset.eventually_all _).mpr (marked_row p h t)] with z u
    exact Finset.sum_congr rfl u
  rw [Deform.mean,Real.circleAverage_congr_codiscreteWithin l one_ne_zero]
  by_cases b : v = 1
  · simp only [b,ite_true,true_and]
    rw [Real.circleAverage_fun_sum (fun U _ ↦ (marked_cont U t).circleIntegrable zero_le_one)]
    by_cases d : p=1
    · rw [d,main_block,Finset.sum_singleton,winding _ t,order,
        ite_eq_left Affine.first_period,mul_one,ite_eq_left rfl]
    rw [ite_eq_right d]
    refine Finset.sum_eq_zero fun U e ↦ ?_
    rw [winding _ t,order,Collar.mem_block.mp e,ite_eq_right d,mul_zero]
  simp only [b,ite_false,false_and,Finset.sum_const_zero,Real.circleAverage_const]

public theorem marked_base (p : ℕ) (t : Inside a) : Deform.baseline p marked a = 0 := by
  have y : Deform.mean p marked a =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun _ ↦ 0) := by
    rw [abs_one]
    filter_upwards [self_mem_codiscreteWithin _,compl_singleton_mem_codiscreteWithin (1:ℂ)]
      with z h l
    rw [marked_mean p t (mem_sphere_zero_iff_norm.mp h),ite_eq_right (fun b ↦ l b.1)]
  rw [Deform.baseline,Real.circleAverage_congr_codiscreteWithin y one_ne_zero,Real.circleAverage_const]

public theorem marked_kernel (p : ℕ) (u : 0 < d) (t : Inside a) :
    Deform.kernel p d marked a 1 = if p=1 then (π:ℂ)/d else 0 := by
  rw [Deform.kernel,RadialSum.average]
  simp only [mul_one,marked_mean p t (unit u _)]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr u),pow_zero]
  · split_ifs <;> simp_all only [zero_div] <;> tauto
  intro i h b
  apply ite_eq_right
  exact fun e ↦ b ((primitive u).pow_inj (Finset.mem_range.mp h) u
    (e.1.trans (pow_zero _).symm))

public theorem marked_moment (n : ℕ) (t : Inside a) :
    Deform.moment n marked a 1 = Rotation.coefficient 1 n / n * π := by
  rcases Nat.eq_zero_or_pos n with rfl|u
  · simp [Deform.moment]
  rw [Deform.moment,Finset.sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,u.ne'⟩),one_pow,pow_one,Nat.div_one,
    marked_kernel 1 u t,marked_base 1 t,ite_eq_left rfl,sub_zero]
  · ring
  intro p b e
  have v := Nat.div_pos (Nat.le_of_dvd u (Nat.dvd_of_mem_divisors b)) (divisor_pos b)
  rw [one_pow,marked_kernel _ v (t.pow p),marked_base _ (t.pow p),ite_eq_right e,sub_zero,mul_zero]

public theorem marked_sum (t : Inside a) :
    HasSum (fun n ↦ Deform.moment n marked a 1) ((π:ℂ)^3/15) := by
  have h := (Rotation.atom one_pos).mul_right (π:ℂ)
  rw [show (π:ℂ)^2/15*π=π^3/15 by ring] at h
  exact h.congr_fun fun n ↦ marked_moment n t

public theorem selected (t : q.Prime) :
    HasSum (fun n ↦ channelAt q n marked)
      (-(1/(q:ℂ)^2) * ((π:ℂ)^2/15) * π) := by
  have h := (multiple_sum one_pos q).mul_right (π:ℂ)
  rw [selector,Rotation.unitary,ite_eq_left (Nat.coprime_one_right _),LogMean.mu,
    ArithmeticFunction.moebius_apply_prime t,Int.cast_neg,Int.cast_one,neg_div] at h
  refine h.congr_fun fun n ↦ ?_
  rw [channelAt,marked_moment n (radius_inside t.pos)]
  split <;> simp

public theorem exact_jump (t : q.Prime) : Deform.test q marked = -2*(π:ℂ) := by
  rw [Deform.test,(selected t).tsum_eq]
  have u : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

end TracePair.Jump

end
end MandelbrotArea.Periods.RadialSum
