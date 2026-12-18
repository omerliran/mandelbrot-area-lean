module

public import MandelbrotArea.RadialSumDeformAxis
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
# A phase test for the area along every scale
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
open Product (axis particle Positive)
variable {u v : ℂ}

@[expose] public def mean (p : ℕ) (F : ℂ → ℂ) (a v : ℂ) :=
  circleAverage (fun z ↦ slice p v F (a*z)) 0 1

@[expose] public def part (p : ℕ) (a : ℂ) :=
  ∑ U ∈ Collar.block p, circleAverage (fun z ↦ flux (extended U) (a*z)) 0 1

public lemma part_one (p : ℕ) : part p 1 = (area p:ℂ) := by
  simp only [part,one_mul,Moving.flux_mean,Collar.area_block,Complex.ofReal_sum]

public lemma diagonal (U : ↑components) (t : Inside a) :
    Positive (extended U a * conj (extended U a)) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact ⟨_,sq_pos_of_pos (norm_pos_iff.mpr (point_ne U t)),rfl⟩

public lemma row_axis (p : ℕ) (h : ‖v‖ = 1) (t : Inside a)
    (U : ↑components) (e : U ∈ Collar.block p) :
    ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
      (∑ V ∈ Collar.block p, particle axis (a*z) U (extended V (v*(a*z)))) =
        if v = 1 then flux (extended U) (a*z) else 0 := by
  have b (V : ↑components) (l : V ∈ Collar.block p) :
      ∀ᶠ z in codiscreteWithin (Metric.sphere (0:ℂ) 1),
        particle axis (a*z) U (extended V (v*(a*z))) =
          if V = U then (if v = 1 then flux (extended U) (a*z) else 0) else 0 := by
    by_cases d : U = V ∧ v = 1
    · obtain ⟨rfl,rfl⟩ := d
      filter_upwards [self_mem_codiscreteWithin _] with z u
      have y := t.mul (inside (mem_sphere_zero_iff_norm.mp u))
      simp [particle,axis,diagonal _ y,flux]
    filter_upwards [distinct ((Collar.mem_block.mp e).trans (Collar.mem_block.mp l).symm)
      h t d] with z u
    rw [particle,axis,ite_eq_right u,mul_zero]
    split_ifs <;> tauto
  filter_upwards [(Finset.eventually_all _).mpr b] with z u
  rw [Finset.sum_congr rfl u,Finset.sum_ite_eq',ite_eq_left e]

public lemma flux_cont (U : ↑components) (t : Inside a) :
    ContinuousOn (fun z ↦ flux (extended U) (a*z)) (Metric.sphere 0 1) := by
  intro z e
  have h := at_circle U (t.bound (mem_sphere_zero_iff_norm.mp e).le)
  have v := ((continuousAt_const.mul continuousAt_id).continuousWithinAt :
    ContinuousWithinAt (fun z : ℂ ↦ a*z) (Metric.sphere 0 1) z)
  exact (((continuousWithinAt_const.mul v).mul (h.deriv.continuousAt.comp_continuousWithinAt v)).mul
    (Complex.continuous_conj.continuousAt.comp_continuousWithinAt
      (h.continuousAt.comp_continuousWithinAt v)))

public theorem mean_axis (p : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    mean p axis a v = if v = 1 then part p a else 0 := by
  have l : (fun z ↦ slice p v axis (a*z)) =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun z ↦ ∑ U ∈ Collar.block p, if v = 1 then flux (extended U) (a*z) else 0) := by
    rw [abs_one]
    filter_upwards [(Finset.eventually_all _).mpr (row_axis p h t)] with z u
    exact Finset.sum_congr rfl u
  rw [mean,Real.circleAverage_congr_codiscreteWithin l one_ne_zero]
  by_cases b : v = 1
  · simp only [b]
    exact Real.circleAverage_fun_sum (fun U _ ↦ (flux_cont U t).circleIntegrable zero_le_one)
  simp only [ite_eq_right b,Finset.sum_const_zero,Real.circleAverage_const]

@[expose] public def baseline (p : ℕ) (F : ℂ → ℂ) (a : ℂ) :=
  circleAverage (mean p F a) 0 1

@[expose] public def kernel (p d : ℕ) (F : ℂ → ℂ) (a v : ℂ) :=
  RadialSum.average d (fun y ↦ mean p F a (y*v))

@[expose] public def moment (n : ℕ) (F : ℂ → ℂ) (a v : ℂ) :=
  ∑ p ∈ n.divisors, Rotation.coefficient p (n/p) *
    (kernel p (n/p) F (a^p) (v^p) - baseline p F (a^p))

public lemma one_one (n : ℕ) (F : ℂ → ℂ) :
    moment n F 1 1 = centered F n := by
  have y (p : ℕ) : mean p F 1 = Rotation.mean p F := by funext v; simp [mean,Rotation.mean]
  simp [moment,kernel,y,baseline,centered,Rotation.kernel,Rotation.baseline]

public lemma axis_base (p : ℕ) (t : Inside a) : baseline p axis a = 0 := by
  have y : mean p axis a =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun _ ↦ 0) := by
    rw [abs_one]
    filter_upwards [self_mem_codiscreteWithin _,compl_singleton_mem_codiscreteWithin (1:ℂ)]
      with z h l
    rw [mean_axis p t (mem_sphere_zero_iff_norm.mp h),ite_eq_right (show z ≠ 1 from l)]
  rw [baseline,Real.circleAverage_congr_codiscreteWithin y one_ne_zero,Real.circleAverage_const]

public theorem axis_kernel (p : ℕ) (u : 0 < d) (t : Inside a) (h : ‖v‖ = 1) :
    kernel p d axis a v = if v^d = 1 then part p a / d else 0 := by
  have : NeZero d := ⟨u.ne'⟩
  have y (i : ℕ) : ‖rotor d ^ i * v‖ = 1 := by rw [norm_mul,unit u,h,one_mul]
  rw [kernel,RadialSum.average]
  by_cases b : v^d = 1
  · obtain ⟨i,l,e⟩ := (primitive u).eq_pow_of_pow_eq_one (show (v⁻¹)^d = 1 by rw [inv_pow,b,inv_one])
    have t' : rotor d ^ i * v = 1 := by rw [e,inv_mul_cancel₀ (nonzero h)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr l),mean_axis p t (y i),
      ite_eq_left t',ite_eq_left b]
    intro j w r
    rw [mean_axis p t (y j),ite_eq_right]
    intro e'
    exact r ((primitive u).pow_inj (Finset.mem_range.mp w) l
      (mul_right_cancel₀ (nonzero h) (e'.trans t'.symm)))
  rw [ite_eq_right b,Finset.sum_eq_zero,zero_div]
  intro i _
  rw [mean_axis p t (y i),ite_eq_right]
  intro e
  have x := congrArg (· ^ d) e
  rw [mul_pow,pow_right_comm,(primitive u).pow_eq_one,one_pow,one_mul,one_pow] at x
  exact b x

public theorem axis_moment (n : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    moment n axis a v = if v^n = 1 then moment n axis a 1 else 0 := by
  have y (p : ℕ) (e : p ∈ n.divisors) : 0 < n/p := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
      (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  by_cases b : v^n = 1
  · rw [ite_eq_left b]
    refine Finset.sum_congr rfl fun p e ↦ ?_
    rw [axis_kernel p (y p e) (t.pow p) (by rw [norm_pow,h,one_pow]),
      ← pow_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e),ite_eq_left b,one_pow,
      axis_kernel p (y p e) (t.pow p) norm_one,one_pow,ite_eq_left rfl]
  rw [ite_eq_right b]
  refine Finset.sum_eq_zero fun p e ↦ ?_
  rw [axis_kernel p (y p e) (t.pow p) (by rw [norm_pow,h,one_pow]),
    ← pow_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e),ite_eq_right b,axis_base p (t.pow p)]
  simp

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
