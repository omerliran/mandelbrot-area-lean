module

public import MandelbrotArea.RadialSumDeformRational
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
# Finite polynomial evaluation of positive moments in the relative chart parameter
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

open Product (particle)
variable {v : ℂ}

public theorem straight_deriv (p j : ℕ) (t : ‖w‖ ≤ 1) :
    deriv (straight p j) w =
      (j+1:ℂ) * ∑ U ∈ Collar.block p, extended U w ^ j * deriv (extended U) w := by
  have v (U : ↑components) (_ : U ∈ Collar.block p) :=
    (at_circle U t).differentiableAt.hasDerivAt.fun_pow (j+1)
  unfold straight
  rw [(HasDerivAt.fun_sum v).deriv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_succ,Nat.add_sub_cancel,mul_assoc]

public theorem straight_slice (p j : ℕ) (a : ℂ) (t : ‖w‖ ≤ 1) :
    slice p a (·^j) w =
      (-Rotation.scale j) * ((w*deriv (straight p j) w)*conj (straight p j (a*w))) := by
  have d : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [slice,straight_deriv p j t,straight,map_sum,Finset.mul_sum (a:=(j+1:ℂ)),
    Finset.mul_sum (a:=w),Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [particle,Rotation.scale,mul_pow,pow_succ,map_mul,map_pow]
  field_simp

public theorem straight_mean (p j : ℕ) (t : Inside a) (v : ℂ) :
    mean p (·^j) a v = -Rotation.scale j * form 0 (straight p j) a v := by
  rw [mean,form,← smul_eq_mul,← Real.circleAverage_fun_smul]
  refine Real.circleAverage_congr_sphere fun z e ↦ ?_
  simpa only [pow_zero,inv_one,Nat.cast_zero,zero_mul,sub_zero,one_mul,smul_eq_mul] using
    straight_slice p j v (t.bound (show ‖z‖ = 1 by simpa using e).le)

public lemma positive_base (p j : ℕ) (t : Inside a) : baseline p (·^j) a = 0 := by
  have y : mean p (·^j) a = (fun v ↦ -Rotation.scale j • form 0 (straight p j) a v) :=
    funext (straight_mean p j t)
  rw [baseline,y,Real.circleAverage_fun_smul,full_angle _ (straight_holomorphic _ _) t,smul_zero]

public theorem straight_kernel (j p : ℕ) (t : Inside a) (y : ‖v‖ = 1) (u : 0 < d) :
    HasSum (fun k : ℕ ↦ argument a v ^ (d*k) * Rotation.term j p d k)
      (RadialSum.average d (fun x ↦ form 0 (straight p j) a (x*v))) := by
  have b := decompose 0 (straight_holomorphic p j) t y u
  have h : principal d 0 (straight p j) (argument a v) = 0 := by simp [principal,selected,energy]
  rw [h,sub_zero] at b
  refine b.congr_fun fun k ↦ ?_
  rw [Rotation.term,add_zero,straight_coeff,map_ratCast,sq,mul_assoc (↑(d*k):ℂ)]

@[expose] public def positiveTerm (j p d : ℕ) (s : ℂ) :=
  -Rotation.scale j * ∑ k ∈ Finset.range (2*(j+1)+1), s^(d*k) * Rotation.term j p d k

public theorem positive_kernel (j : ℕ) (t : Inside a) (y : ‖v‖ = 1) (h : 0 < p) (u : 0 < d) :
    kernel p d (·^j) a v = positiveTerm j p d (argument a v) := by
  have b := straight_kernel j p t y u
  have l : RadialSum.average d (fun x ↦ form 0 (straight p j) a (x*v)) =
      ∑ k ∈ Finset.range (2*(j+1)+1), argument a v ^ (d*k) * Rotation.term j p d k := by
    refine b.unique (hasSum_sum_of_ne_finset_zero fun k e ↦ ?_)
    have w := lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))
      ((Nat.le_mul_of_pos_left _ u).trans (Nat.le_mul_of_pos_left _ h))
    rw [vanish _ _ h w,mul_zero]
  rw [kernel,positiveTerm,← l]
  unfold RadialSum.average
  simp_rw [straight_mean p j t]
  rw [← Finset.mul_sum,mul_div_assoc]

@[expose] public def positiveGroup (j n : ℕ) (s : ℂ) :=
  ∑ p ∈ n.divisors, Rotation.coefficient p (n/p) * positiveTerm j p (n/p) (s^p)

public theorem positive_eq (j n : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    moment n (·^j) a v = positiveGroup j n (argument a v) := by
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have b := Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2
  have u := Nat.div_pos (Nat.le_of_dvd b (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  rw [positive_base p j (t.pow p),sub_zero,
    positive_kernel j (t.pow p) (by rw [norm_pow,h,one_pow]) (divisor_pos e) u,argument_pow]

public theorem positive_support (t : Inside a) (y : ‖v‖ = 1) (h : 2*(j+1) < n) :
    moment n (·^j) a v = 0 := by
  rw [positive_eq _ _ t y]
  refine Finset.sum_eq_zero fun p e ↦ ?_
  rw [positiveTerm,Finset.sum_eq_zero,mul_zero,mul_zero]
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl|v
  · simp [Rotation.term]
  rw [vanish _ _ (divisor_pos e),mul_zero]
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e)]
  exact h.trans_le (Nat.le_mul_of_pos_right _ v)

@[expose] public def positiveValue (j : ℕ) (s : ℂ) :=
  ∑ n ∈ Finset.range (2*(j+1)+1), positiveGroup j n s

public theorem positive_evaluation (j : ℕ) (t : Inside a) (h : ‖v‖ = 1) :
    HasSum (fun n ↦ moment n (·^j) a v) (positiveValue j (argument a v)) := by
  rw [positiveValue,Finset.sum_congr rfl (fun n _ ↦ (positive_eq j n t h).symm)]
  exact hasSum_sum_of_ne_finset_zero fun _ e ↦
    positive_support t h (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))

open LogMean.Post.Laurent (RationalOn Q q_iff q_nat)

public theorem positive_rational (j : ℕ) :
    RationalOn domain (fun z ↦ positiveValue j z / (π:ℂ)) := by
  simp only [positiveValue,positiveGroup,positiveTerm,Finset.sum_div,
    show ∀ a b c : ℂ, a*(b*c)/π = a*((b/π)*c) by intros; ring]
  refine RationalOn.sum _ (fun n z ↦ ∑ p ∈ n.divisors,
    Rotation.coefficient p (n/p) * ((-Rotation.scale j / (π:ℂ)) *
    ∑ k ∈ Finset.range (2*(j+1)+1), (z^p)^(n/p*k) * Rotation.term j p (n/p) k)) fun n _ ↦ ?_
  refine RationalOn.sum _ (fun p z ↦ Rotation.coefficient p (n/p) *
    ((-Rotation.scale j / (π:ℂ)) *
    ∑ k ∈ Finset.range (2*(j+1)+1), (z^p)^(n/p*k) * Rotation.term j p (n/p) k)) fun p _ ↦ ?_
  rw [neg_div]
  refine (RationalOn.const (rational_coefficient _ _)).mul
    ((RationalOn.const (Q.neg_mem (scale_rational _))).mul ?_)
  refine RationalOn.sum _ (fun k z ↦ (z^p)^(n/p*k) * Rotation.term j p (n/p) k) fun k _ ↦ ?_
  exact ((RationalOn.input.pow _).pow _).mul (RationalOn.const
    (Q.mul_mem (q_nat _) (Q.pow_mem (q_iff.mpr ⟨_,rfl⟩) _)))

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
