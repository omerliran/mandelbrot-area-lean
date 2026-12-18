module

public import MandelbrotArea.RadialSumDeformModel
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
# Normalized limits throughout the fixed offsets above the prime gap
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

public lemma top_main (h : m ≤ 2*q) :
    ‖chartPower 1 (2*q) m‖ ≤ (2:ℝ)^m / 4^q := by
  rw [main_above h,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,norm_div,
    norm_div,norm_neg,norm_one,Complex.norm_ofNat,mul_left_comm,← pow_add,
    Nat.add_sub_of_le h,div_pow,one_pow]
  rw [show (2:ℝ)^(2*q) = 4^q by rw [pow_mul]; norm_num,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _) (by positivity)

public lemma top_second (m q : ℕ) :
    ‖chartPower 2 q m‖ ≤ (2:ℝ)^m / 4^q := by
  rw [second_chart,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,norm_neg,
    norm_one,one_pow,one_mul,norm_div,norm_neg,norm_one,Complex.norm_ofNat,
    div_pow,one_pow,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _) (by positivity)

@[expose] public def gauge (m q : ℕ) := (2:ℂ)^q / (q:ℂ)^(m+1)

public lemma lower_order {G : ℕ → ℂ} (m : ℕ)
    (h : ∀ᶠ q in atTop, ‖G q‖ ≤ (2:ℝ)^(q+m+1) / 4^q) :
    Tendsto (fun q : ℕ ↦ (q:ℂ)⁻¹^4 * (gauge m q * G q)) atTop (𝓝 0) := by
  have y : Tendsto (fun q : ℕ ↦ (q:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have u := (y.pow 4).mul_const ((2:ℝ)^(m+1))
  rw [zero_pow (by decide : 4≠0),zero_mul] at u
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [h,eventually_gt_atTop 0] with q e t
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast,norm_mul,gauge,norm_div,norm_pow,
    norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have a : (2:ℝ)^q * ((2:ℝ)^(q+m+1) / 4^q) = (2:ℝ)^(m+1) := by
    rw [Nat.add_assoc,pow_add,mul_div_assoc',← mul_assoc,← pow_add,← two_mul,pow_mul,
      show (2:ℝ)^2=4 by norm_num,mul_div_cancel_left₀ _ (by positivity)]
  exact (mul_le_mul (div_le_self (by positivity) (one_le_pow₀
    (show (1:ℝ) ≤ q by exact_mod_cast t))) e (norm_nonneg _) (by positivity)).trans_eq a

public lemma mixed_limit (m : ℕ) :
    Tendsto (fun q : ℕ ↦ (q:ℂ)⁻¹^4 *
      (gauge m q * chartPower 1 (2*q) (q+m+1))) atTop (𝓝 0) ∧
    Tendsto (fun q : ℕ ↦ (q:ℂ)⁻¹^4 *
      (gauge m q * chartPower 2 q (q+m+1))) atTop (𝓝 0) := by
  refine ⟨lower_order m ?_,lower_order m (Eventually.of_forall fun _ ↦ top_second _ _)⟩
  filter_upwards [eventually_ge_atTop (m+1)] with q e
  exact top_main (by omega)

@[expose] public def scaledMoment (m q : ℕ) :=
  ((π:ℂ)/30 * (q:ℂ)^3 * 4^q / (q:ℂ)^(2*m)) * test q (·^(q+m-1))

public lemma scaled_formula (t : q.Prime) (u : Odd q) (h : 2*(m+1)<q) :
    scaledMoment (m+1) q =
      (Rotation.weight q:ℂ) * (((q:ℂ)+(m+1:ℂ))/q)⁻¹ *
       ((gauge m q * chartPower q 1 (q+m+1))^2 +
       (((q:ℂ)⁻¹^4 * (gauge m q * chartPower q 1 (q+m+1))^2)/2 +
        (gauge m q * chartPower q 1 (q+m+1)) *
          ((6/5)*((q:ℂ)⁻¹^4 * (gauge m q * chartPower 1 (2*q) (q+m+1))) -
           (4/5)*((q:ℂ)⁻¹^4 * (gauge m q * chartPower 2 q (q+m+1)))))) := by
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have b : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have v : (q:ℂ)+(m+1:ℂ) ≠ 0 := by exact_mod_cast (by omega : q+(m+1) ≠ 0)
  rw [scaledMoment,← Nat.add_assoc q m 1,Nat.add_sub_cancel,excess t u (by omega) (by omega),
    expression,Nat.cast_add,Nat.cast_one,Nat.cast_add,add_assoc (q:ℂ),gauge,
    show (4:ℂ)^q = ((2:ℂ)^q)^2 by rw [pow_right_comm]; norm_num,
    mul_comm 2 (m+1),pow_mul]
  field_simp

public lemma weight_limit :
    Tendsto (fun n ↦ (Rotation.weight (prime n):ℂ)) atTop (𝓝 1) := by
  have h := ((inverse_nat.comp prime_tendsto).pow 2).const_add 1
  rw [zero_pow (by decide : 2≠0),add_zero] at h
  have b := h.inv₀ one_ne_zero
  rw [inv_one] at b
  refine b.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [comp_apply]
  rw [weight_prime (is_prime n),localFactor]
  push_cast
  rw [inv_pow,one_div]

public theorem band_limit (m : ℕ) :
    Tendsto (fun n ↦ scaledMoment (m+1) (prime n)) atTop
      (𝓝 (1 / ((m+1).factorial:ℂ)^2)) := by
  have a := weight_limit.mul (((relative (m+1:ℂ)).comp prime_tendsto).inv₀ one_ne_zero)
  obtain ⟨b,d⟩ := mixed_limit m
  have e := first_limit m
  have f := (inverse_nat.comp prime_tendsto).pow 4
  have l := (b.comp prime_tendsto).const_mul (6/5:ℂ)
  have r := (d.comp prime_tendsto).const_mul (4/5:ℂ)
  have u := a.mul ((e.pow 2).add (((f.mul (e.pow 2)).div_const 2).add (e.mul (l.sub r))))
  rw [inv_one,one_mul,one_mul,zero_pow (by decide : 4≠0),zero_mul,zero_div,
    mul_zero,mul_zero,sub_zero,mul_zero,add_zero,add_zero,div_pow,
    pow_right_comm (-1:ℂ) _ 2,neg_one_sq,one_pow] at u
  refine u.congr' ?_
  filter_upwards [prime_tendsto.eventually (eventually_gt_atTop (2*(m+1)))] with n h
  exact (scaled_formula (is_prime n) ((is_prime n).odd_of_ne_two (by omega)) h).symm

public theorem every_offset (m : ℕ) :
    Tendsto (fun n ↦ scaledMoment m (prime n)) atTop
      (𝓝 (if m = 0 then -1 else 1 / (m.factorial:ℂ)^2)) := by
  rcases m with _|m
  · simpa only [scaledMoment,scaled,mul_zero,zero_mul,pow_zero,div_one,Nat.add_zero,
      ite_true] using scaled_limit
  rw [ite_eq_right (Nat.succ_ne_zero _)]
  exact band_limit m

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
