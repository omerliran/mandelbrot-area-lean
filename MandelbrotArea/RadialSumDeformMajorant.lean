module

public import MandelbrotArea.RadialSumDeformGrowth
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
# Uniform summability of the growing interval of offsets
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

public lemma gauge_first (t : q.Prime) (u : Odd q) (h : 2*(m+1)<q) :
    gauge m q * chartPower q 1 (q+m+1) = ((q:ℂ)+(m+1:ℂ))/q * sample m q := by
  have y : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  rw [gauge,first_as_sample t u h,Nat.cast_add,pow_succ]
  field_simp
  ring

public lemma length_bound (h : 2*(m+1)<q) :
    1 ≤ ‖((q:ℂ)+(m+1:ℂ))/q‖ ∧ ‖((q:ℂ)+(m+1:ℂ))/q‖ ≤ 2 := by
  have b : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  rw [← Nat.cast_succ,← Nat.cast_add,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    one_le_div b,div_le_iff₀ b]
  exact ⟨by exact_mod_cast (show q ≤ q+(m+1) by omega),
    by exact_mod_cast (show q+(m+1) ≤ 2*q by omega)⟩

public lemma gauge_second (t : 0 < q) (h : ‖z‖ ≤ (2:ℝ)^(q+m+1)/4^q) :
    ‖gauge m q * z‖ ≤ 2^(m+1) := by
  rw [norm_mul,gauge,norm_div,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
  have a : (2:ℝ)^q * ((2:ℝ)^(q+m+1) / 4^q) = (2:ℝ)^(m+1) := by
    rw [Nat.add_assoc,pow_add,mul_div_assoc',← mul_assoc,← pow_add,← two_mul,pow_mul,
      show (2:ℝ)^2=4 by norm_num,mul_div_cancel_left₀ _ (by positivity)]
  exact (mul_le_mul (div_le_self (by positivity) (one_le_pow₀
    (show (1:ℝ) ≤ q by exact_mod_cast t))) h (norm_nonneg _) (by positivity)).trans_eq a

public lemma factored (t : q.Prime) (u : Odd q) (h : 2*(m+1)<q) :
    scaledMoment (m+1) q = (Rotation.weight q:ℂ) * sample m q *
      ((1+(q:ℂ)⁻¹^4/2) * (gauge m q * chartPower q 1 (q+m+1)) +
       (q:ℂ)⁻¹^4 * ((6/5)*(gauge m q * chartPower 1 (2*q) (q+m+1)) -
         (4/5)*(gauge m q * chartPower 2 q (q+m+1)))) := by
  have a : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have v : (q:ℂ)+(m+1:ℂ) ≠ 0 := by exact_mod_cast (by omega : q+(m+1) ≠ 0)
  rw [scaled_formula t u h,gauge_first t u h]
  field_simp
  ring

public lemma sample_crude (b : 2*(m+1)<q) :
    ‖sample m q‖ ≤ ((2:ℝ)^11)^(m+1) :=
  (sample_bound b).trans (div_le_self (by positivity)
    (by exact_mod_cast Nat.factorial_pos m))

public lemma combination {H A D : ℂ} (t : 0 < q) (f : ‖H‖ ≤ 2*B)
    (g : ‖A‖ ≤ B) (l : ‖D‖ ≤ B) :
    ‖(1+(q:ℂ)⁻¹^4/2)*H + (q:ℂ)⁻¹^4*((6/5)*A-(4/5)*D)‖ ≤ 8*B := by
  have u : ‖(q:ℂ)⁻¹^4‖ ≤ 1 := by
    rw [norm_pow,norm_inv,Complex.norm_natCast]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast t))
  have a : ‖1+(q:ℂ)⁻¹^4/2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_div,Complex.norm_ofNat]
    linarith
  have b : ‖(6/5:ℂ)‖ ≤ 2 := by norm_num
  have c : ‖(4/5:ℂ)‖ ≤ 2 := by norm_num
  have d : ‖(6/5)*A-(4/5)*D‖ ≤ 2*B+2*B :=
    (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul b g (norm_nonneg _) (by norm_num)))
      ((norm_mul_le _ _).trans (mul_le_mul c l (norm_nonneg _) (by norm_num))))
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul a f (norm_nonneg _) (by norm_num)))
    ((norm_mul_le _ _).trans (mul_le_mul u d (norm_nonneg _) zero_le_one))).trans ?_)
  linarith

@[expose] public def constant : ℝ := 8*((2:ℝ)^11)^2

public theorem uniform_bound (t : q.Prime) (u : Odd q) (h : 2*(m+1)<q) :
    ‖scaledMoment (m+1) q‖ ≤ constant^(m+1) / m.factorial := by
  have y : (2:ℝ)^(m+1) ≤ ((2:ℝ)^11)^(m+1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have f : ‖gauge m q * chartPower q 1 (q+m+1)‖ ≤ 2*((2:ℝ)^11)^(m+1) := by
    rw [gauge_first t u h,norm_mul]
    exact mul_le_mul (length_bound h).2 (sample_crude h) (norm_nonneg _) (by norm_num)
  have g := (gauge_second t.pos (top_main (by omega : q+m+1 ≤ 2*q))).trans y
  have l := (gauge_second t.pos (top_second (q+m+1) q)).trans y
  rw [factored t u h,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Rotation.weight_pos q).le]
  have b := mul_le_of_le_one_left (norm_nonneg (sample m q)) (Rotation.weight_bound q)
  refine (mul_le_mul (b.trans (sample_bound h)) (combination t.pos f g l)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [constant,mul_pow,pow_right_comm ((2:ℝ)^11)]
  have a : (8:ℝ) ≤ 8^(m+1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a
    (sq_nonneg (((2:ℝ)^11)^(m+1)))) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
