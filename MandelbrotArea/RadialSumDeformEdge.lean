module

public import MandelbrotArea.RadialSumDeformGap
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
# The critical chart traces in the first positive order beyond the moment gap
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

open Means (chartPower)

public lemma count_one : Arithmetic.count 1 = 1 := by simpa using Means.all_count (p:=1) one_pos

public lemma count_prime (t : q.Prime) : 1 + Arithmetic.count q = 2^(q-1) := by
  have y := Means.all_count t.pos
  rwa [Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,count_one] at y

public lemma main_power (q : ℕ) : chartPower 1 q q = (1/2:ℂ)^q := by
  rw [← Moving.term_trace,Moving.term_eq]
  change ∑ U ∈ (Collar.block 1).attach, coeff (fun z ↦ extended U.val z ^ q) q = _
  rw [Finset.sum_attach _ (fun U ↦ coeff (fun z ↦ extended U z ^ q) q),main_block,Finset.sum_singleton]
  simpa using Tip.cardioid_power q 0

public lemma odd_power (t : q.Prime) (h : Odd q) : chartPower q 1 q = 0 := by
  have b := power_trace (le_refl (q-1))
  rw [ite_eq_left rfl,Nat.sub_add_cancel t.pos,decompose_centers t.pos] at b
  have u : ∑ p ∈ q.divisors, chartPower p (q/p) q = -1/(-2:ℂ)^q := by
    refine (Finset.sum_congr rfl ?_).trans b
    intro p _
    rw [Means.centers_eq,Finset.sum_image Tip.inject_central.injOn,← Finset.sum_attach]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Tip.length_eq,Collar.mem_block.mp U.property]
  rw [Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Nat.div_one,Nat.div_self t.pos,
    main_power,h.neg_pow,div_pow,one_pow,neg_div_neg_eq] at u
  exact add_left_cancel (u.trans (add_zero _).symm)

public lemma even_pair (b : 0 < p) (y : Odd p) (e : Odd d) (u : p*d=q) :
    chartPower (2*p) d q = -chartPower p (2*d) q := by
  have l : 0 < d := e.pos
  have v : Means.deficit p = 0 := by
    rw [Means.deficit,dite_eq_right b.ne',ite_eq_right (Nat.not_even_iff_odd.mpr y)]
  rw [Means.critical_mean (show 0 < 2*p by omega) l (by rw [mul_assoc,u]),
    Means.critical_mean b (show 0 < 2*d by omega) (by rw [mul_left_comm,u]),
    ite_eq_right (Nat.not_even_iff_odd.mpr e),ite_eq_left (even_two_mul d),Means.deficit_double b,v,add_zero,mul_neg]

public lemma top_pair (b : 0 < p) (y : Odd p) (e : Odd d) (u : p*d=j+1) (s : ℂ) :
    Rotation.coefficient p (2*d) * positiveTerm j p (2*d) (s^p) +
      Rotation.coefficient (2*p) d * positiveTerm j (2*p) d (s^(2*p)) = 0 := by
  have v : ¬ 2 ∣ p*d := fun t ↦ (Nat.not_even_iff_odd.mpr (y.mul e)) (even_iff_two_dvd.mpr t)
  have h := Rotation.sign Nat.prime_two v
  have z : p*(2*d) = 2*(j+1) := by rw [mul_left_comm,u]
  have w : (2*p)*d = 2*(j+1) := by rw [mul_assoc,u]
  rw [short_term (by omega : j+1<p*(2*d)),short_term (by omega : j+1<(2*p)*d)]
  simp only [Rotation.coefficient,Rotation.term,h,mul_one,Moving.term_trace,
    even_pair b y e u,← pow_mul,z,w,Nat.cast_mul,Nat.cast_ofNat]
  have l : (d:ℂ) ≠ 0 := by exact_mod_cast e.pos.ne'
  field_simp
  ring

public lemma top_zero (u : Odd (j+1)) (s : ℂ) : positiveGroup j (2*(j+1)) s = 0 := by
  obtain ⟨l,b⟩ := split_prime Nat.prime_two (fun h ↦ (Nat.not_even_iff_odd.mpr u) (even_iff_two_dvd.mpr h))
    (Nat.succ_pos _)
  rw [positiveGroup,l,Finset.sum_union b,Finset.sum_image (fun _ _ _ _ y ↦ Nat.mul_left_cancel
    (by decide : 0 < 2) y),← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p e ↦ ?_
  have t := Nat.dvd_of_mem_divisors e
  have y : Odd (p*((j+1)/p)) := by rwa [Nat.mul_div_cancel' t]
  obtain ⟨a,w⟩ := Nat.odd_mul.mp y
  rw [Nat.mul_div_assoc _ t,Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  exact top_pair (divisor_pos e) a w (Nat.mul_div_cancel' t) s

public lemma edge_term (e : p*d=j+1) (s : ℂ) :
    positiveTerm j p d (s^p) =
      -Rotation.scale j * (s^(j+1) * (d*(chartPower p d (j+1))^2) +
        s^(2*(j+1)) * (↑(d*2)*(chartPower p (d*2) (j+1))^2)) := by
  have t := Nat.pos_of_mul_pos_right (by omega : 0 < p*d)
  have b : ∀ k : ℕ, 3 ≤ k → Rotation.term j p d k = 0 := by
    intro k h
    refine vanish _ _ t ?_
    rw [← mul_assoc,e,mul_comm _ k]
    exact Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos j)
  have l : Finset.range 3 ⊆ Finset.range (2*(j+1)+1) :=
    Finset.range_mono (by omega)
  rw [positiveTerm,← Finset.sum_subset l (fun k _ h ↦ by rw [b k (Nat.not_lt.mp
    (mt Finset.mem_range.mpr h)),mul_zero]),Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Rotation.term,mul_zero,Nat.cast_zero,zero_mul,zero_add,mul_one,
    ← pow_mul,← mul_assoc p d,e,Moving.term_trace,mul_comm (j+1) 2]

public theorem edge_group (t : (j+1).Prime) (h : Odd (j+1)) (s : ℂ) :
    positiveGroup j (j+1) s =
      ((Rotation.weight (j+1):ℂ) * -Rotation.scale j) *
      (-(s/4)^(j+1) + 2*((Arithmetic.count (j+1):ℂ)^2-1)*(s/4)^(2*(j+1))) := by
  have u := Means.midpoint t.pos one_pos
  rw [mul_one,mul_one] at u
  have l := Means.midpoint one_pos t.pos
  rw [one_mul,count_one,Nat.cast_one,one_mul] at l
  rw [positiveGroup,Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Nat.div_one,
    Nat.div_self t.pos,edge_term (by rw [one_mul] : 1*(j+1)=j+1),
    edge_term (by rw [mul_one] : (j+1)*1=j+1)]
  have y : ((↑(j+1)):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have b : ((-4:ℂ)⁻¹^(j+1))^2 = ((4:ℂ)^(2*(j+1)))⁻¹ := by
    rw [inv_pow,h.neg_pow,inv_neg,neg_sq,inv_pow,mul_comm (2:ℕ),pow_mul]
  have w : ((1/2:ℂ)^(j+1))^2 = ((4:ℂ)^(j+1))⁻¹ := by
    rw [pow_right_comm,show (1/2:ℂ)^2 = 4⁻¹ by norm_num,inv_pow]
  simp only [Rotation.coefficient,Rotation.unitary,LogMean.mu,ArithmeticFunction.moebius_apply_prime t,
    mul_one,one_mul,Int.cast_neg,Int.cast_one,Nat.cast_one,ArithmeticFunction.moebius_apply_one,
    main_power,odd_power t h,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_comm (j+1) 2,l,u]
  rw [ite_eq_left (show (j+1).Coprime 1 by simp),
    ite_eq_left (show Nat.Coprime 1 (j+1) by simp),mul_pow,b,w]
  simp only [Nat.cast_mul,Nat.cast_ofNat,div_pow]
  field_simp
  ring

public theorem channel_edge (t : (j+1).Prime) (h : Odd (j+1)) (n : ℕ) :
    channelAt (j+1) n (·^j) =
      if n = j+1 then positiveGroup j (j+1) (scaleAt (j+1)) else 0 := by
  by_cases l : j+1 ∣ n
  · obtain ⟨k,rfl⟩ := l
    rw [channelAt,ite_eq_left (dvd_mul_right _ _)]
    have b := radius_inside t.pos
    have u : j+1 > 0 := t.pos
    rcases lt_trichotomy k 2 with r|rfl|r
    · interval_cases k
      · simp [moment]
      rw [mul_one,ite_eq_left rfl,positive_eq _ _ b norm_one]
      rfl
    · rw [positive_eq _ _ b norm_one,mul_comm _ 2,top_zero h,ite_eq_right (by omega)]
    have w := Nat.mul_lt_mul_of_pos_right r u
    rw [mul_comm k] at w
    rw [positive_support b norm_one w,ite_eq_right (by omega)]
  rw [channelAt,ite_eq_right l,ite_eq_right (fun e ↦ l (by rw [e]))]

public theorem test_edge (t : (j+1).Prime) (h : Odd (j+1)) :
    test (j+1) (·^j) =
      (30/(π:ℂ)^2) * (↑(j+1):ℂ)^2 *
      (((Rotation.weight (j+1):ℂ) * -Rotation.scale j) *
      (-(scaleAt (j+1)/4)^(j+1) +
        2*((Arithmetic.count (j+1):ℂ)^2-1)*(scaleAt (j+1)/4)^(2*(j+1)))) := by
  rw [test,funext (channel_edge t h)]
  have y := (hasSum_ite_eq (j+1) (positiveGroup j (j+1) (scaleAt (j+1)))).tsum_eq
  rw [y,edge_group t h]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
