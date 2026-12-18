module

public import MandelbrotArea.RadialSumDeformBand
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
# A uniform factorial bound for the normalized critical trace near the prime gap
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

open LogMean.Post.Laurent (First)
local notation "cf" => PowerSeries.coeff

public lemma series_coeff (h : i ≤ 2*m) : ‖cf i (Offset.scaled m)‖ ≤ m * (2:ℝ)^(7*m) := by
  rcases i with _|i
  · rw [Offset.scaled_const,norm_zero]
    positivity
  rw [Offset.scaled_coeff,norm_mul,norm_mul,norm_pow,norm_neg,Complex.norm_ofNat,
    Complex.norm_natCast,mul_comm _ (m:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left (Offset.channel_bound i (i+m)) (by positivity :
    0 ≤ (2:ℝ)^(i+1))).trans
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

public lemma multiply_linear {P : First} (h : ∀ j ≤ n, ‖cf j P‖ ≤ B) (k i : ℕ) (t : i ≤ n) :
    ‖cf i (P * (1-PowerSeries.X)^k)‖ ≤ B*2^k := by
  induction k generalizing i with
  | zero => simpa using h i t
  | succ k ih =>
    rw [pow_succ,← mul_assoc,mul_sub,mul_one,map_sub,pow_succ,mul_two,mul_add]
    refine (norm_sub_le _ _).trans (add_le_add (ih _ t) ?_)
    rcases i with _|i
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,PowerSeries.constantCoeff_X,
        mul_zero,norm_zero]
      exact le_trans (norm_nonneg _) (ih _ t)
    rw [PowerSeries.coeff_succ_mul_X]
    exact ih _ (by omega)

public lemma num_bound (h : i ≤ 2*m) :
    ‖(Offset.num m i:ℂ)‖ ≤ (m:ℝ) * 2^(8*m) := by
  rw [Offset.num_eq,Offset.cleared]
  refine (multiply_linear (fun _ l ↦ series_coeff l) m i h).trans_eq ?_
  rw [mul_assoc,← pow_add,show 7*m+m=8*m by omega]

public lemma factor_bound (b : 2*(m+1)<q) (a : i ≤ 2*(m+1)) (l : j < m) :
    ‖factor i j q‖ ≤ 2 := by
  have d : 0 < q := by omega
  have y : factor i j q = ((↑(q+1+j-i)):ℂ) / q := by
    rw [factor,Nat.cast_sub d,Nat.cast_sub (show i ≤ q+1+j by omega)]
    push_cast
    ring
  rw [y,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    div_le_iff₀ (show 0 < (q:ℝ) by exact_mod_cast d)]
  exact_mod_cast (show q+1+j-i ≤ 2*q by omega)

public lemma product_bound (b : 2*(m+1)<q) (a : i ≤ 2*(m+1)) :
    ‖(Offset.num (m+1) i:ℂ) * ∏ j ∈ Finset.range m, factor i j q‖ ≤
      (↑(m+1):ℝ) * 2^(9*(m+1)) := by
  rw [norm_mul,norm_prod]
  have h := Finset.prod_le_prod₀ (s:=Finset.range m) (f:=fun j ↦ ‖factor i j q‖)
    (g:=fun _ ↦ (2:ℝ)) (fun _ _ ↦ norm_nonneg _)
    (fun _ e ↦ factor_bound b a (Finset.mem_range.mp e))
  rw [Finset.prod_const,Finset.card_range] at h
  refine (mul_le_mul (num_bound a) h (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
    (Nat.cast_nonneg _)

public theorem sample_bound (b : 2*(m+1)<q) :
    ‖sample m q‖ ≤ ((2:ℝ)^11)^(m+1) / m.factorial := by
  rw [sample_eq,norm_mul,norm_neg,norm_inv,Complex.norm_natCast,Nat.factorial_succ,
    Nat.cast_mul]
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum
    (fun i e ↦ product_bound b (Nat.le_of_lt_succ (Finset.mem_range.mp e))))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have u : (↑(m+1):ℝ) ≠ 0 := by positivity
  have v : (↑m.factorial:ℝ) ≠ 0 := by positivity
  have a : (↑(2*(m+1)+1):ℝ) ≤ 2^(2*(m+1)) := by
    exact_mod_cast (show 2*(m+1)+1 ≤ 2^(2*(m+1)) by
      exact Nat.succ_le_iff.mpr (Nat.lt_two_pow_self))
  rw [show 11=2+9 by decide,pow_add (2:ℝ) 2 9,mul_pow,← pow_mul,← pow_mul]
  field_simp
  exact a

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
