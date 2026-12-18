module

public import MandelbrotArea.RadialSumDeformWindow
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
# An absolute bound for all positive moments including the large offsets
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

@[expose] public def length (j : ℕ) := 2*(j+1)+1
@[expose] public def cost (j : ℕ) : ℝ := (↑(j+1):ℝ) * 4^(j+1)

public lemma term_bound (t : 0 < p) (j d k : ℕ) :
    ‖Rotation.term j p d k‖ ≤ ((↑(j+1):ℝ)*2^(j+1))^2 := by
  rcases Nat.eq_zero_or_pos (d*k) with e|h
  · rw [Rotation.term,e,Nat.cast_zero,zero_mul,norm_zero]
    positivity
  have u : (1:ℝ) ≤ p := by exact_mod_cast t
  have a := Exterior.coarse t h (Nat.succ_pos j)
  have b : (↑(d*k):ℝ) * ‖(Moving.term p (j+1) (d*k):ℂ)‖ ≤ (↑(j+1):ℝ)*2^(j+1) := by
    refine le_trans ?_ a
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) u) (norm_nonneg _)
  have v := (le_mul_of_one_le_left (norm_nonneg _) (show (1:ℝ) ≤ ↑(d*k) by
    exact_mod_cast h)).trans b
  rw [Rotation.term,norm_mul,Complex.norm_natCast,norm_pow,sq,← mul_assoc,sq]
  exact mul_le_mul b v (norm_nonneg _) (by positivity)

public lemma positive_bound (t : 0 < p) (h : ‖z‖ ≤ 1) (j d : ℕ) :
    ‖positiveTerm j p d z‖ ≤ π * length j * cost j := by
  rw [positiveTerm,norm_mul,norm_neg,Rotation.scale,norm_div,norm_neg,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,← Nat.cast_succ,Complex.norm_natCast]
  have u (k : ℕ) (_ : k ∈ Finset.range (2*(j+1)+1)) :
      ‖z^(d*k) * Rotation.term j p d k‖ ≤ ((↑(j+1):ℝ)*2^(j+1))^2 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)).trans
      (term_bound t j d k)
  have v := (norm_sum_le _ _).trans (Finset.sum_le_sum u)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at v
  refine (mul_le_mul_of_nonneg_left v (by positivity :
    0 ≤ π/(↑(j+1):ℝ))).trans_eq ?_
  rw [length,cost,mul_pow,pow_right_comm (2:ℝ),show (2:ℝ)^2=4 by norm_num]
  field_simp

public lemma contribution_bound (h : ‖z‖ ≤ 1) (j : ℕ) (e : p ∈ n.divisors) :
    ‖Rotation.coefficient p (n/p) * positiveTerm j p (n/p) (z^p)‖ ≤ π * length j * cost j := by
  have u := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
    (Nat.dvd_of_mem_divisors e)) (divisor_pos e)
  have b : ‖Rotation.coefficient p (n/p)‖ ≤ 1 :=
    (coefficient_bound p (n/p)).trans (div_le_self zero_le_one (by exact_mod_cast u))
  have v : ‖z^p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (positive_bound (divisor_pos e) v _ _)

public lemma group_bound (h : ‖z‖ ≤ 1) (j n : ℕ) :
    ‖positiveGroup j n z‖ ≤ n * (π * length j * cost j) := by
  rw [positiveGroup]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ e ↦ contribution_bound h j e))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self _))
    (by unfold cost; positivity)

public lemma channel_bound (t : 0 < q) (j n : ℕ) :
    ‖channelAt q n (·^j)‖ ≤ n * (π * length j * cost j) := by
  rw [channelAt]
  split
  · rw [positive_eq _ _ (radius_inside t) norm_one]
    exact group_bound (scale_inside t).2 _ _
  rw [norm_zero]
  unfold cost
  positivity

public lemma channel_cut (t : 0 < q) (h : n ∉ Finset.range (length j)) :
    channelAt q n (·^j) = 0 := by
  rw [channelAt,positive_support (radius_inside t) norm_one
    (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr h))),ite_self]

public lemma channel_sum_bound (t : 0 < q) (j : ℕ) :
    ∑' n, ‖channelAt q n (·^j)‖ ≤ π * (length j:ℝ)^3 * cost j := by
  have a : 0 ≤ cost j := by unfold cost; positivity
  rw [tsum_eq_sum (s:=Finset.range (length j)) (fun n e ↦ by rw [channel_cut t e,norm_zero])]
  refine (Finset.sum_le_sum (fun n e ↦ (channel_bound t j n).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp e).le)
      (by positivity)))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

public lemma channel_summable (t : 0 < q) (j : ℕ) :
    Summable (fun n ↦ channelAt q n (·^j)) := by
  refine summable_of_ne_finset_zero (s:=Finset.range (length j)) fun _ e ↦ channel_cut t e

public lemma test_bound (t : 0 < q) (j : ℕ) :
    ‖test q (·^j)‖ ≤ 30/π * (q:ℝ)^2 * (length j:ℝ)^3 * cost j := by
  rw [test,norm_mul,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm (channel_summable t j).norm).trans (channel_sum_bound t j))
    (by positivity : 0 ≤ 30/π^2*(q:ℝ)^2)).trans_eq ?_
  field_simp

public lemma scaled_bound (t : 0 < q) (m : ℕ) :
    ‖scaledMoment m q‖ ≤ (q:ℝ)^5 * (↑(2*(q+m)+1):ℝ)^3 * (↑(q+m):ℝ) *
      4^(2*q+m) / (q:ℝ)^(2*m) := by
  rw [scaledMoment,norm_mul,norm_div,norm_mul,norm_mul,norm_div,norm_pow,norm_pow,norm_pow,
    Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (test_bound t (q+m-1)) (by positivity :
    0 ≤ π/30*(q:ℝ)^3*4^q/(q:ℝ)^(2*m))).trans_eq ?_
  rw [cost,length,Nat.sub_add_cancel (by omega : 0<q+m),show 2*q+m=q+(q+m) by omega,pow_add (4:ℝ) q (q+m)]
  field_simp

@[expose] public def base : ℝ := 16^9*4^5

public theorem upper_tail (t : 0 < q) (h : q ≤ 2*m) :
    ‖scaledMoment m q‖ ≤ (base / (q:ℝ)^2)^m := by
  refine (scaled_bound t m).trans ?_
  have u : 0 < m := by omega
  have a : 7*m ≤ (16:ℕ)^m := by
    have y : 7 ≤ 8^m := le_trans (by decide : 7 ≤ 8) (le_self_pow₀ (by decide) u.ne')
    rw [show 16 = 8*2 by decide,mul_pow]
    exact Nat.mul_le_mul y (Nat.lt_two_pow_self.le)
  have l : (↑(2*(q+m)+1):ℝ) ≤ 16^m := by exact_mod_cast (show 2*(q+m)+1 ≤ 16^m by omega)
  have b : (q:ℝ) ≤ 16^m := by exact_mod_cast (show q ≤ 16^m by omega)
  have y : (↑(q+m):ℝ) ≤ 16^m := by exact_mod_cast (show q+m ≤ 16^m by omega)
  rw [base,div_pow,mul_pow,pow_right_comm (16:ℝ),← pow_mul (4:ℝ),← pow_mul (q:ℝ)]
  refine div_le_div_of_nonneg_right (mul_le_mul ?_
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)) (by positivity)
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) b _)
    (pow_le_pow_left₀ (by positivity) l _) (by positivity) (by positivity)) y
      (by positivity) (by positivity)).trans_eq ?_
  ring

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
