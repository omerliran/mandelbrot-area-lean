module

public import MandelbrotArea.RadialSumPairPeriods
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
# Polynomial suppression of every order at the common growth rate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

public lemma exp_bound {x : ℝ} (b : x ≤ 1) (l : (n:ℝ) ≤ j*x) :
    (1-x)^j ≤ ((2:ℝ)^n)⁻¹ := by
  refine (pow_le_pow_left₀ (sub_nonneg.mpr b) (Real.one_sub_le_exp_neg x) j).trans ?_
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg]
  apply inv_anti₀ (by positivity)
  have y : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) y n).trans ?_
  rwa [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]

public lemma large_exponent (r : ℕ) :
    ∀ᶠ P : ℕ in atTop, (P*r:ℝ)*exponent ≤ 2^P := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).mul_const
    ((r:ℝ)*exponent)
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt_const zero_lt_one] with P l
  rw [pow_one,div_mul_eq_mul_div,div_lt_one (by positivity),← mul_assoc] at l
  exact l.le

public theorem suppression (r : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∀ j : ℕ, 2^(21*P) ≤ j →
      normalized j ≤ (r+1:ℝ)*((2:ℝ)^(P*r))⁻¹ := by
  filter_upwards [eventually_ge_atTop (r+2),large_exponent r] with P a b
  intro j h
  have t : 0 < exponent := exponent_pos
  have v : ((2:ℝ)^(20*P))⁻¹ / exponent ≤ 1 :=
    (div_le_one t).mpr ((inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans one_exponent)
  have l : ((P*r:ℕ):ℝ) ≤ j * (((2:ℝ)^(20*P))⁻¹ / exponent) := by
    rw [Nat.cast_mul,← mul_div_assoc,le_div_iff₀ t,← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
    rw [← pow_add,show P+20*P = 21*P by omega]
    exact_mod_cast h
  refine (normalized_model a j).trans ?_
  rw [add_mul,one_mul,add_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (exp_bound v l) (Nat.cast_nonneg _)) _

public abbrev scale (j : ℕ) := Nat.log (2^21) j

public theorem scale_large : Tendsto scale atTop atTop := by
  refine tendsto_atTop.mpr fun l ↦ ?_
  exact (eventually_ge_atTop ((2^21)^l)).mono fun _ h ↦ Nat.le_log_of_pow_le (by norm_num) h

public lemma scale_low (t : 0 < j) : 2^(21*scale j) ≤ j := by
  rw [pow_mul]
  exact Nat.pow_log_le_self _ t.ne'

public lemma scale_high (q j : ℕ) :
    (j:ℝ)^q ≤ 2^(21*q) * (2:ℝ)^(scale j * (21*q)) := by
  have h : (j:ℝ) ≤ ((2:ℝ)^21)^(scale j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2^21) j).le
  refine (pow_le_pow_left₀ (by positivity) h q).trans_eq ?_
  rw [← pow_add,← pow_mul,← pow_mul]
  congr 1
  ring

public theorem polynomial_bound (q : ℕ) :
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, (j:ℝ)^q * normalized j ≤ C := by
  refine ⟨2^(21*q) * (((21*q:ℕ):ℝ) + 1),?_⟩
  filter_upwards [scale_large.eventually (suppression (21*q)),eventually_gt_atTop 0]
    with j b t
  refine (mul_le_mul (scale_high q j) (b j (scale_low t)) (normalized_pos j).le
    (by positivity)).trans_eq ?_
  field_simp

public theorem summable (q : ℕ) : Summable (fun j : ℕ ↦ (j:ℝ)^q * normalized j) := by
  obtain ⟨C,b⟩ := polynomial_bound (q+2)
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [b,eventually_gt_atTop 0] with j d t
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (normalized_pos _).le),
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rw [pow_add] at d
  exact le_trans (le_of_eq (by ring)) d

public theorem rapid (q : ℕ) :
    Tendsto (fun j : ℕ ↦ (j:ℝ)^q * normalized j) atTop (𝓝 0) :=
  (summable q).tendsto_atTop_zero

public theorem diagonal_summable (q : ℕ) :
    Summable (fun j : ℕ ↦ (j:ℝ)^q * ((diagonal j:ℝ) / exponent ^ j)) :=
  (summable q).of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity)
    (div_nonneg (diagonal_pos j).le (pow_pos exponent_pos _).le))
    (fun j ↦ mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (average_le j j) (pow_pos exponent_pos _).le) (by positivity))

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
