module

public import MandelbrotArea.RadialSumRotationRational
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
# All nonnegative moments of the same rotated projection
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open Product (particle)

@[expose] public def straight (p j : ℕ) (z : ℂ) :=
  ∑ U ∈ Collar.block p, extended U z ^ (j+1)

public theorem straight_holomorphic (p j : ℕ) :
    AnalyticOnNhd ℂ (straight p j) (closedBall 0 1) := by
  intro z e
  exact Finset.analyticAt_fun_sum _ fun U _ ↦ (at_circle U (mem_closedBall_zero_iff.mp e)).fun_pow _

public theorem straight_coeff (p j k : ℕ) :
    coeff (straight p j) k = (Moving.term p (j+1) k:ℂ) := by
  have v (U : ↑components) (_ : U ∈ Collar.block p) : AnalyticAt ℂ
      (fun z ↦ extended U z ^ (j+1)) 0 :=
    (at_circle U (by simp : ‖(0:ℂ)‖ ≤ 1)).fun_pow _
  rw [Moving.term_eq]
  unfold straight
  rw [LogMean.Post.Laurent.sum_coeff _ _ v,← Finset.sum_attach (Collar.block p)]
  rfl

public theorem straight_deriv (p j : ℕ) (t : ‖w‖ = 1) :
    deriv (straight p j) w =
      (j+1:ℂ) * ∑ U ∈ Collar.block p, extended U w ^ j * deriv (extended U) w := by
  have v (U : ↑components) (_ : U ∈ Collar.block p) :=
    (at_circle U t.le).differentiableAt.hasDerivAt.fun_pow (j+1)
  unfold straight
  rw [(HasDerivAt.fun_sum v).deriv,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_succ,Nat.add_sub_cancel,mul_assoc]

public theorem straight_slice (p j : ℕ) (a : ℂ) (t : ‖w‖ = 1) :
    slice p a (·^j) w =
      (-scale j) * ((w*deriv (straight p j) w)*conj (straight p j (a*w))) := by
  have d : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [slice,straight_deriv p j t,straight,map_sum,Finset.mul_sum (a:=(j+1:ℂ)),
    Finset.mul_sum (a:=w),Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [particle,scale,mul_pow,pow_succ,map_mul,map_pow]
  field_simp

public theorem straight_mean (p j : ℕ) (a : ℂ) :
    mean p (·^j) a = -scale j * normPair 0 (straight p j) a := by
  rw [mean,normPair,← smul_eq_mul,← Real.circleAverage_fun_smul]
  refine Real.circleAverage_congr_sphere fun z e ↦ ?_
  simpa only [pow_zero,Nat.cast_zero,zero_mul,sub_zero,one_mul,smul_eq_mul] using
    straight_slice p j a (w:=z) (by simpa using e)

@[expose] public def term (j p d k : ℕ) :=
  (↑(d*k):ℂ) * (Moving.term p (j+1) (d*k):ℂ)^2

public theorem straight_kernel (j p : ℕ) (t : 0 < d) :
    HasSum (term j p d) (RadialSum.average d (normPair 0 (straight p j))) := by
  have y := positive_series t 0 (straight_holomorphic p j)
  have h : principal d 0 (straight p j) = 0 := by simp [principal,selected,energy]
  rw [h,sub_zero] at y
  refine y.congr_fun fun k ↦ ?_
  rw [term,add_zero,straight_coeff,map_ratCast,sq,mul_assoc]

@[expose] public def positiveTerm (j p d : ℕ) :=
  -scale j * ∑ k ∈ Finset.range (2*(j+1)+1), term j p d k

public lemma vanish (j k : ℕ) (t : 0 < p) (v : 2*(j+1) < p*(d*k)) :
    term j p d k = 0 := by
  rw [term,Moving.vanishes t v,zero_pow (by decide : 2 ≠ 0),mul_zero]

public theorem positive_kernel (j : ℕ) (t : 0 < p) (u : 0 < d) :
    kernel p d (·^j) = positiveTerm j p d := by
  have h := straight_kernel j p u
  have y : RadialSum.average d (normPair 0 (straight p j)) =
      ∑ k ∈ Finset.range (2*(j+1)+1), term j p d k := by
    refine h.unique (hasSum_sum_of_ne_finset_zero fun k e ↦ vanish _ _ t ?_)
    exact lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))
      ((Nat.le_mul_of_pos_left _ u).trans (Nat.le_mul_of_pos_left _ t))
  rw [kernel,positiveTerm,← y]
  unfold RadialSum.average
  simp_rw [straight_mean]
  rw [← Finset.mul_sum,mul_div_assoc]

@[expose] public def positiveGroup (j n : ℕ) :=
  ∑ p ∈ n.divisors, coefficient p (n/p) * positiveTerm j p (n/p)

public theorem positive_eq (j n : ℕ) : group (·^j) n = positiveGroup j n := by
  refine Finset.sum_congr rfl fun p e ↦ ?_
  have t := Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2
  have u := Nat.div_pos (Nat.le_of_dvd t (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  rw [contribution,positive_kernel j (divisor_pos e) u]

public theorem positive_support (h : 2*(j+1) < n) : group (·^j) n = 0 := by
  rw [positive_eq]
  refine Finset.sum_eq_zero fun p e ↦ ?_
  rw [positiveTerm,Finset.sum_eq_zero,mul_zero,mul_zero]
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl|v
  · simp [term]
  refine vanish _ _ (divisor_pos e) ?_
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e)]
  exact h.trans_le (Nat.le_mul_of_pos_right _ v)

@[expose] public def positiveValue (j : ℕ) :=
  ∑ n ∈ Finset.range (2*(j+1)+1), positiveGroup j n

public theorem positive_evaluation (j : ℕ) : HasSum (group (·^j)) (positiveValue j) := by
  rw [positiveValue,Finset.sum_congr rfl (fun n _ ↦ (positive_eq j n).symm)]
  exact hasSum_sum_of_ne_finset_zero fun _ e ↦
    positive_support (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))

open LogMean.Post.Laurent (Q q_iff q_nat)

public theorem positive_rational (j : ℕ) :
    ∃ r : ℚ, HasSum (group (·^j)) ((r:ℂ) * π) := by
  have v : positiveValue j / (π:ℂ) ∈ Q := by
    rw [positiveValue,Finset.sum_div]
    refine Q.sum_mem fun n _ ↦ ?_
    rw [positiveGroup,Finset.sum_div]
    refine Q.sum_mem fun p _ ↦ ?_
    rw [positiveTerm,mul_div_assoc,mul_div_right_comm]
    refine Q.mul_mem (rational_coefficient _ _) (Q.mul_mem ?_ ?_)
    · rw [scale,← neg_div,neg_neg,div_right_comm,div_self (by exact_mod_cast Real.pi_ne_zero)]
      exact Q.div_mem Q.one_mem (Q.add_mem (q_nat _) Q.one_mem)
    exact Q.sum_mem fun _ _ ↦ Q.mul_mem (q_nat _) (Q.pow_mem (q_iff.mpr ⟨_,rfl⟩) _)
  obtain ⟨r,e⟩ := q_iff.mp v
  refine ⟨r,?_⟩
  rw [e,div_mul_cancel₀ _ (by exact_mod_cast Real.pi_ne_zero)]
  exact positive_evaluation j

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
