module

public import MandelbrotArea.RadialSumDeformTrace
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
# The two surviving chart terms in the range between q and 3q/2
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

public lemma second_pair (t : q.Prime) (h : q < j+1) (b : 2*(j+1)<q*3) :
    chartPower q 2 (j+1) = -chartPower q 1 (j+1)/2 - chartPower 1 (2*q) (j+1) := by
  have v := first_two t.pos b
  rw [prime_complete t,prime_complete t,mul_one,main_low h,zero_add,mul_comm q 2] at v
  linear_combination v/2

public lemma complete_double (u : Odd q) (t : q.Prime) (m : ℕ) :
    complete (2*q) 1 m = complete q 2 m + chartPower 2 q m + chartPower (2*q) 1 m := by
  obtain ⟨l,b⟩ := split_prime Nat.prime_two (fun h ↦ (Nat.not_even_iff_odd.mpr u)
    (even_iff_two_dvd.mpr h)) t.pos
  rw [complete,l,Finset.sum_union b,Finset.sum_image (fun _ _ _ _ y ↦ Nat.mul_left_cancel
    (by decide : 0 < 2) y),mul_one,prime_complete t,Nat.Prime.divisors t,
    Finset.sum_pair t.ne_one.symm,Finset.sum_pair t.ne_one.symm,
    Nat.div_one,Nat.mul_div_cancel _ t.pos,mul_one,Nat.mul_div_cancel_left _ (by decide : 0<2),
    Nat.div_self (Nat.mul_pos (by decide) t.pos),mul_comm q 2,add_assoc _ (chartPower 2 q m)]

public lemma third_pair (t : q.Prime) (u : Odd q) (h : q < j+1) (b : 2*(j+1)<q*3) :
    chartPower (2*q) 1 (j+1) = chartPower q 1 (j+1)/2 - chartPower 2 q (j+1) := by
  have v := complete_zero (show j+1<2*q by omega)
  rw [complete_double u t,prime_complete t,mul_comm q 2,second_pair t h b] at v
  linear_combination v

public lemma two_term (b : 2*(j+1) < p*d*3) (s : ℂ) :
    positiveTerm j p d (s^p) =
      -Rotation.scale j * (s^(p*d) * (d*(chartPower p d (j+1))^2) +
        s^(2*(p*d)) * (↑(d*2)*(chartPower p (d*2) (j+1))^2)) := by
  have v : 0 < p*d := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt b)
  have t := Nat.pos_of_mul_pos_right v
  have a : ∀ k : ℕ, 3 ≤ k → Rotation.term j p d k = 0 := by
    intro k h
    refine vanish _ _ t ?_
    rw [← mul_assoc]
    exact b.trans_le (Nat.mul_le_mul_left _ h)
  have l : Finset.range 3 ⊆ Finset.range (2*(j+1)+1) :=
    Finset.range_mono (by omega)
  rw [positiveTerm,← Finset.sum_subset l (fun k _ h ↦ by rw [a k (Nat.not_lt.mp
    (mt Finset.mem_range.mpr h)),mul_zero]),Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Rotation.term,mul_zero,Nat.cast_zero,zero_mul,zero_add,mul_one,
    ← pow_mul,← mul_assoc p d,Moving.term_trace,mul_comm (p*d) 2]

public lemma short_product (e : j+1 < p*d) (s : ℂ) :
    Rotation.coefficient p d * positiveTerm j p d (s^p) =
      ((Rotation.weight (p*d):ℂ) * -Rotation.scale j) *
      (s^(p*d) * (Rotation.unitary p d * (chartPower p d (j+1))^2)) := by
  have u : 0 < d := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt e)
  have l : (d:ℂ) ≠ 0 := by exact_mod_cast u.ne'
  rw [short_term e,Rotation.term,mul_one,Moving.term_trace,← pow_mul,Rotation.coefficient]
  field_simp

public lemma unitary_one (p : ℕ) : Rotation.unitary p 1 = 1 := by
  rw [Rotation.unitary,ite_eq_left (show Nat.Coprime 1 p by simp),LogMean.mu,
    ArithmeticFunction.moebius_apply_one,Int.cast_one]

public lemma unitary_prime (t : q.Prime) (h : ¬q ∣ p) : Rotation.unitary p q = -1 := by
  rw [Rotation.unitary,ite_eq_left (t.coprime_iff_not_dvd.mpr h),LogMean.mu,
    ArithmeticFunction.moebius_apply_prime t,Int.cast_neg,Int.cast_one]

public lemma unitary_two (t : q.Prime) (u : Odd q) :
    Rotation.unitary 1 (2*q) = 1 ∧ Rotation.unitary q 2 = -1 ∧ Rotation.unitary 2 q = -1 := by
  have y : ¬2 ∣ q := fun h ↦ Nat.not_even_iff_odd.mpr u (even_iff_two_dvd.mpr h)
  have b : ¬q ∣ 2 := t.coprime_iff_not_dvd.mp (Nat.prime_two.coprime_iff_not_dvd.mpr y).symm
  refine ⟨?_,unitary_prime Nat.prime_two y,unitary_prime t b⟩
  rw [Rotation.sign Nat.prime_two (by simpa using y : ¬2 ∣ 1*q),mul_one,
    unitary_prime t b,neg_neg]

public theorem double_group (t : q.Prime) (u : Odd q) (h : q < j+1) (b : 2*(j+1)<q*3)
    (s : ℂ) : positiveGroup j (2*q) s =
      ((Rotation.weight q:ℂ) * -Rotation.scale j) *
      (s^(2*q) * (-(4/5) * chartPower q 1 (j+1) *
        (chartPower 1 (2*q) (j+1) + chartPower 2 q (j+1)))) := by
  have y : ¬2 ∣ q := fun i ↦ Nat.not_even_iff_odd.mpr u (even_iff_two_dvd.mpr i)
  obtain ⟨l,d⟩ := split_prime Nat.prime_two y t.pos
  have x := Nat.prime_two.coprime_iff_not_dvd.mpr y
  have v : (Rotation.weight (2*q):ℂ) = 4/5 * (Rotation.weight q:ℂ) := by
    rw [weight_mul x,weight_prime Nat.prime_two,localFactor]
    push_cast
    norm_num
  have w (p : ℕ) (e : p ∈ (2*q).divisors) : j+1 < p*(2*q/p) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e)]
    omega
  rw [positiveGroup,Finset.sum_congr rfl (fun p e ↦ short_product (w p e) s)]
  simp_rw [Finset.sum_congr (s₁:=(2*q).divisors) (s₂:=(2*q).divisors) rfl
    (fun p e ↦ show ((Rotation.weight (p*(2*q/p)):ℂ) * -Rotation.scale j) *
       (s^(p*(2*q/p)) * (Rotation.unitary p (2*q/p) * (chartPower p (2*q/p) (j+1))^2)) =
       ((Rotation.weight (2*q):ℂ) * -Rotation.scale j) *
       (s^(2*q) * (Rotation.unitary p (2*q/p) * (chartPower p (2*q/p) (j+1))^2)) by
         rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e)])]
  rw [← Finset.mul_sum,← Finset.mul_sum,l,Finset.sum_union d,
    Finset.sum_image (fun _ _ _ _ i ↦ Nat.mul_left_cancel (by decide : 0 < 2) i),
    Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Finset.sum_pair t.ne_one.symm,
    Nat.div_one,Nat.mul_div_cancel _ t.pos,mul_one,Nat.mul_div_cancel_left _ (by decide : 0<2),
    Nat.div_self (Nat.mul_pos (by decide) t.pos),unitary_one,(unitary_two t u).1,
    (unitary_two t u).2.1,(unitary_two t u).2.2,v,second_pair t h b,third_pair t u h b]
  ring

public theorem first_group (t : q.Prime) (h : q < j+1) (b : 2*(j+1)<q*3)
    (s : ℂ) : positiveGroup j q s =
      ((Rotation.weight q:ℂ) * -Rotation.scale j) *
      (s^q * (chartPower q 1 (j+1))^2 + s^(2*q) *
      (chartPower q 1 (j+1)^2 / 2 + 2*chartPower q 1 (j+1)*chartPower 1 (2*q) (j+1))) := by
  have y : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  rw [positiveGroup,Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Nat.div_one,Nat.div_self t.pos,
    two_term (by simpa using b : 2*(j+1)<1*q*3),
    two_term (by simpa using b : 2*(j+1)<q*1*3)]
  simp only [Rotation.coefficient,unitary_one,unitary_prime t t.not_dvd_one,mul_one,one_mul,
    Nat.cast_one,main_low h,mul_comm q 2,second_pair t h b,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

public theorem excess_sum (t : q.Prime) (b : 2*(j+1)<q*3) :
    (∑' n, channelAt q n (·^j)) = positiveGroup j q (scaleAt q) +
      positiveGroup j (2*q) (scaleAt q) := by
  have u := radius_inside t.pos
  rw [tsum_eq_sum (s:={q,2*q})]
  · rw [Finset.sum_pair (by have := t.pos; omega : q ≠ 2*q),channelAt,channelAt,
      ite_eq_left (dvd_refl q),ite_eq_left (dvd_mul_left q 2),
      positive_eq _ _ u norm_one,positive_eq _ _ u norm_one]
    rfl
  intro n e
  rw [channelAt]
  split
  next y =>
    obtain ⟨d,rfl⟩ := y
    rcases Nat.eq_zero_or_pos d with rfl|l
    · simp [moment]
    have v : 3 ≤ d := by
      by_contra! v
      interval_cases d <;> simp [mul_comm q 2] at e
    exact positive_support u norm_one (b.trans_le (Nat.mul_le_mul_left _ v))
  rfl

@[expose] public def expression (q m : ℕ) (H A D : ℂ) :=
  30*(q:ℂ)^2 * (Rotation.weight q:ℂ) / ((π:ℂ)*m) *
    ( (q:ℂ)⁻¹^4 * H^2 + (q:ℂ)⁻¹^8 * (H^2/2 + H*(6/5*A-4/5*D)) )

public theorem excess (t : q.Prime) (u : Odd q) (h : q < j+1) (b : 2*(j+1)<q*3) :
    test q (·^j) = expression q (j+1)
      (chartPower q 1 (j+1)) (chartPower 1 (2*q) (j+1)) (chartPower 2 q (j+1)) := by
  rw [test,excess_sum t b,first_group t h b,double_group t u h b,
    mul_comm 2 q,pow_mul,scale_power t.pos,Rotation.scale,expression,Nat.cast_succ]
  have v : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have y : (j+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp
  ring

public theorem finite_response (t : q.Prime) (u : Odd q) (h : 2*(m+1) < q) :
    test q (·^(q+m)) = expression q (q+m+1)
      ((↑(q+m)+1:ℂ) *
        ((↑((Offset.model m).eval ((q-1:ℕ):ℚ)):ℂ) / (-2:ℂ)^(q-1)))
      ((1/2:ℂ)^(q+m+1) * (((q+m+1).choose (2*q-(q+m+1)):ℂ)*(-1/2:ℂ)^(2*q-(q+m+1))))
      ((-1:ℂ)^(q+m+1) * (((q+m+1).choose q:ℂ) * (-1/4:ℂ)^q)) := by
  rw [excess t u (by omega) (by omega),prime_polynomial t h.le,main_above (by omega),second_chart]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
