module

public import MandelbrotArea.RadialSumDeformNull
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
# The larger positive moment gap from cancellation on prime periods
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

public lemma pair_cancel (t : q.Prime) (h : j+1 < q) :
    (Moving.term 1 (j+1) q:ℂ) + (Moving.term q (j+1) 1:ℂ) = 0 := by
  have e : j < q-1 := by omega
  have b := power_trace e.le
  rw [ite_eq_right e.ne,Nat.sub_add_cancel t.pos,decompose_centers t.pos] at b
  have u : ∑ p ∈ q.divisors, Means.chartPower p (q/p) (j+1) = 0 := by
    refine (Finset.sum_congr rfl ?_).trans b
    intro p _
    rw [Means.centers_eq,Finset.sum_image Tip.inject_central.injOn,← Finset.sum_attach]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Tip.length_eq,Collar.mem_block.mp U.property]
  rw [Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Nat.div_one,Nat.div_self t.pos] at u
  rwa [Moving.term_trace,Moving.term_trace]

public lemma short_term (h : j+1 < p*d) (a : ℂ) :
    positiveTerm j p d a =
      -Rotation.scale j * (a^d * Rotation.term j p d 1) := by
  have b : 0 < p := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  rw [positiveTerm,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)),mul_one]
  intro k _ e
  rcases Nat.eq_zero_or_pos k with rfl|y
  · simp [Rotation.term]
  have v : 2*(j+1) < p*(d*k) := by
    rw [← mul_assoc,mul_comm (2:ℕ)]
    exact (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 2)).trans_le
      (Nat.mul_le_mul_left _ (by omega))
  rw [vanish _ _ b v,mul_zero]

public theorem prime_positive (t : q.Prime) (h : j+1 < q) (s : ℂ) :
    positiveGroup j q s = 0 := by
  have p := pair_cancel t h
  have a : 0 < q := t.pos
  have b : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have v : (Moving.term q (j+1) 1:ℂ) = -(Moving.term 1 (j+1) q:ℂ) :=
    eq_neg_of_add_eq_zero_left ((add_comm _ _).trans p)
  rw [positiveGroup,Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Nat.div_one,
    Nat.div_self a,short_term (by simpa using h : j+1<1*q),
    short_term (by simpa using h : j+1<q*1)]
  simp only [Rotation.coefficient,Rotation.unitary,LogMean.mu,ArithmeticFunction.moebius_apply_prime t,
    Rotation.term,pow_one,mul_one,one_mul,Int.cast_neg,Int.cast_one,Nat.cast_one,
    ArithmeticFunction.moebius_apply_one,v]
  rw [ite_eq_left (show q.Coprime 1 by simp),ite_eq_left (show Nat.Coprime 1 q by simp)]
  field_simp
  ring

public theorem positive_gap (t : q.Prime) (h : j+1 < q) (e : q ∣ n) (b : Inside a) :
    moment n (·^j) a 1 = 0 := by
  obtain ⟨k,rfl⟩ := e
  rcases lt_trichotomy k 1 with y|rfl|y
  · simp [moment,show k=0 by omega]
  · rw [mul_one,positive_eq _ _ b norm_one,prime_positive t h]
  apply positive_support b norm_one
  rw [mul_comm 2]
  exact (Nat.mul_lt_mul_of_pos_right h (by decide : 0<2)).trans_le (Nat.mul_le_mul_left _ y)

public theorem full_gap (t : q.Prime) (m : ℤ) (b : -(q:ℤ) ≤ m) (h : m+1 < (q:ℤ)) :
    test q (·^m) = 0 := by
  by_cases u : m < 0
  · exact moment_gap t m b (by omega)
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt u)
  have e : j+1 < q := by omega
  have y (n : ℕ) : channelAt q n (·^j) = 0 := by
    rw [channelAt]
    split
    next d => exact positive_gap t e d (radius_inside t.pos)
    rfl
  simp only [test,zpow_natCast,y,tsum_zero,mul_zero]

public theorem no_short_response (s : ℕ → Finset ℤ) (c : ℕ → ℤ → ℂ)
    (h : ∀ᶠ n in atTop, ∀ m ∈ s n, -(prime n:ℤ) ≤ m ∧ m+1 < (prime n:ℤ)) :
    ¬Tendsto (fun n ↦ test (prime n) Product.axis -
      ∑ m ∈ s n, c n m * test (prime n) (·^m)) atTop (𝓝 0) := by
  intro y
  refine nonzero_limit (tendsto_nhds_unique axis_limit (y.congr' ?_))
  filter_upwards [h] with n u
  rw [Finset.sum_eq_zero,sub_zero]
  intro m e
  rw [full_gap (is_prime n) m (u m e).1 (u m e).2,mul_zero]

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
