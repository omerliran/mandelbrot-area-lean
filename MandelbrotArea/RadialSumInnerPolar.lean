module

public import MandelbrotArea.RadialSumInnerAverage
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
# Geometric control of the negative Laurent contributions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Inner

open Susceptibility Rotation Deform Forward
open Real (circleAverage)
open Product (particle)
variable {u v : ℂ}

public lemma scale_bound (j : ℕ) : ‖Rotation.scale j‖ ≤ π := by
  rw [Rotation.scale,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    ←Nat.cast_succ,Complex.norm_natCast]
  exact div_le_self Real.pi_pos.le (by exact_mod_cast Nat.succ_pos j)

public lemma regular_bound (j k : ℕ) : ‖coeff (Rotation.regular j 1) k‖ ≤ 4^(j+1) := by
  rw [main_coeff,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  have h : (↑((k+j).choose j):ℝ) ≤ 2^(k+j) := by exact_mod_cast Nat.choose_le_two_pow _ _
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^(j+1))).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

public lemma negative_bound (j n : ℕ) (t : 0 < q) (e : k ∈ Finset.range (j+1+1)) :
    ‖scaleAt q^k / scaleAt q^(j+1) * selected n (j+1) (Rotation.regular j 1) k‖ ≤
      (↑(j+1):ℝ) * 256^(j+1) := by
  have l := Nat.le_of_lt_succ (Finset.mem_range.mp e)
  have a : ‖(k:ℂ)-↑(j+1)‖ ≤ (↑(j+1):ℝ) := by
    rw [norm_sub_rev,←Nat.cast_sub l,Complex.norm_natCast]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have y : ‖scaleAt q^k / scaleAt q^(j+1)‖ ≤ 16^(j+1) := by
    rw [norm_div,norm_pow,norm_pow,div_eq_mul_inv,←inv_pow]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _)
      (scale_inside t).2)).trans (pow_le_pow_left₀ (by positivity) (scale_lo t) _)
  unfold selected
  split
  · rw [norm_mul,Rotation.energy,norm_mul,norm_mul,Complex.norm_conj]
    have u := regular_bound j k
    refine (mul_le_mul y (mul_le_mul (mul_le_mul a u (norm_nonneg _) (by positivity))
      u (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [show (256:ℝ) = 16*4*4 by norm_num,mul_pow,mul_pow]
    ring
  rw [mul_zero,norm_zero]
  positivity

public lemma polar_bound (j n : ℕ) (t : 0 < q) :
    ‖Deform.polar j 1 n (scaleAt q)‖ ≤ 2*(↑(j+1):ℝ)^2 * 256^(j+1) := by
  rw [Deform.polar,Rotation.shift,ite_eq_left rfl,Deform.principal]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ h ↦ negative_bound j n t h)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]) (by positivity)

public lemma boundary_bound (j : ℕ) (t : 0 < q) (e : 0 < n) :
    ‖Deform.boundary j n (scaleAt q)‖ ≤ π * (2*(↑(j+1):ℝ)^2 * 256^(j+1)) := by
  rw [Deform.boundary,Finset.sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,e.ne'⟩),Nat.div_one,pow_one,norm_mul]
  · have b := (coefficient_bound 1 n).trans (div_le_self zero_le_one (by exact_mod_cast e))
    refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
    rw [norm_mul]
    exact mul_le_mul (scale_bound _) (polar_bound j n t) (norm_nonneg _) Real.pi_pos.le
  intro p _ h
  rw [off_main_polar h,mul_zero,mul_zero]

end TracePair.Inner

end
end MandelbrotArea.Periods.RadialSum
