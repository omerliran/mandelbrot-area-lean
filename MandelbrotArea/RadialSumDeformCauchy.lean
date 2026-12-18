module

public import MandelbrotArea.RadialSumDeformGeometric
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
# The ordinary Cauchy transform in the exterior scaling regime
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

@[expose] public def ridge (q : ℕ) (z x : ℂ) := (1-speed q z * x)⁻¹

public lemma ridge_wide (h : Wide q z) : Wide 1 (speed q z) := by
  refine ⟨one_pos,?_⟩
  rw [speed,norm_div,norm_pow,Complex.norm_natCast,Nat.cast_one,one_pow,div_one,
    show base * (‖z‖ / (q:ℝ)^2) = base/(q:ℝ)^2*‖z‖ by ring]
  exact h.2

public lemma ridge_terms (t : Wide q z) (n : ℕ) :
    HasSum (fun m : ℕ ↦ speed q z^m * channelAt q n (·^m))
      (channelAt q n (ridge q z)) := by
  have b : resolvent 1 (speed q z) = ridge q z := by
    funext x
    simp [resolvent,ridge,speed]
  by_cases h : q ∣ n
  · have e := geometric_moment (ridge_wide t) n (radius_inside t.1)
    have i (m : ℕ) : 1+m-1=m := by omega
    rw [b] at e
    simpa only [channelAt,ite_eq_left h,i,speed,Nat.cast_one,one_pow,div_one] using e
  simp only [channelAt,ite_eq_right h,mul_zero]
  exact hasSum_zero

public theorem ridge_channel (t : q.Prime) (h : Wide q z) (n : ℕ) :
    channelAt q n (ridge q z) = speed q z^(q-1) * channelAt q n (resolvent q z) := by
  have y := (hasSum_nat_add_iff' (q-1)).mpr (ridge_terms h n)
  have l (i : ℕ) (e : i ∈ Finset.range (q-1)) :
      speed q z^i * channelAt q n (·^i) = 0 := by
    have b := Finset.mem_range.mp e
    rw [channelAt]
    split
    next u => rw [positive_gap t (by omega) u (radius_inside t.pos),mul_zero]
    rw [mul_zero]
  rw [Finset.sum_eq_zero l,sub_zero] at y
  refine y.unique (((geometric_channel h n).mul_left _).congr_fun fun i ↦ ?_)
  rw [pairTerm,show i+(q-1)=q+i-1 by have := t.pos; omega,
    show q+i-1=q-1+i by have := t.pos; omega,pow_add,mul_assoc]

public theorem ridge_test (t : q.Prime) (h : Wide q z) :
    test q (ridge q z) = speed q z^(q-1) * test q (resolvent q z) := by
  simp only [test,ridge_channel t h,tsum_mul_left]
  ring

public lemma scalar_mean (p : ℕ) (a v b : ℂ) (F : ℂ → ℂ) :
    mean p (fun x ↦ b * F x) a v = b * mean p F a v := by
  rw [mean,mean,← smul_eq_mul,← Real.circleAverage_smul]
  congr 1
  funext w
  simp only [smul_eq_mul,Pi.smul_apply,slice,Product.particle,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

public lemma scalar_moment (n : ℕ) (a b : ℂ) (F : ℂ → ℂ) :
    moment n (fun x ↦ b * F x) a 1 = b * moment n F a 1 := by
  have s (p : ℕ) (y : ℂ) : baseline p (fun x ↦ b * F x) y = b * baseline p F y := by
    rw [baseline,baseline,← smul_eq_mul,← Real.circleAverage_smul]
    congr 1
    exact funext fun v ↦ scalar_mean p y v b F
  rw [moment,moment,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [s,kernel,RadialSum.average,scalar_mean,← Finset.mul_sum]
  ring

public theorem scalar_test (q : ℕ) (b : ℂ) (F : ℂ → ℂ) :
    test q (fun x ↦ b * F x) = b * test q F := by
  have h (n : ℕ) : channelAt q n (fun x ↦ b * F x) = b * channelAt q n F := by
    rw [channelAt,channelAt]
    split
    · exact scalar_moment _ _ _ _
    rw [mul_zero]
  simp only [test,h,tsum_mul_left]
  ring

@[expose] public def transform (q : ℕ) (c : ℂ) := test q (fun x ↦ (c-x)⁻¹)

public theorem transform_identity (t : q.Prime) (h : Wide q z) (y : z ≠ 0) :
    transform q ((q:ℂ)^2/z) = speed q z ^ q * test q (resolvent q z) := by
  have e : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have b : (fun x ↦ ((q:ℂ)^2/z-x)⁻¹) = (fun x ↦ speed q z * ridge q z x) := by
    funext x
    rw [ridge,speed,show (q:ℂ)^2/z-x=(q^2/z)*(1-z/q^2*x) by field_simp,
      mul_inv,inv_div]
  rw [transform,b,scalar_test,ridge_test t h,← mul_assoc,← pow_succ',Nat.sub_add_cancel t.pos]

@[expose] public def exteriorTest (q : ℕ) (z : ℂ) :=
  (π:ℂ)/30 * q^3 * (4*((q:ℂ)^2/z))^q * transform q ((q:ℂ)^2/z)

public theorem exterior_limit (h : z ≠ 0) :
    Tendsto (fun n ↦ exteriorTest (prime n) z) atTop
      (𝓝 (Complex.regularizedHGFun 0 {1} z - 2)) := by
  refine (resolvent_limit z).congr' ?_
  filter_upwards [prime_tendsto.eventually (wide_eventual z)] with n i
  have e : (prime n:ℂ) ≠ 0 := by exact_mod_cast (is_prime n).ne_zero
  rw [exteriorTest,transform_identity (is_prime n) i h,speed,← mul_assoc,
    mul_assoc _ ((_ * _) ^ prime n),← mul_pow,show
      4 * ((prime n:ℂ)^2/z) * (z/(prime n:ℂ)^2) = 4 by field_simp]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
