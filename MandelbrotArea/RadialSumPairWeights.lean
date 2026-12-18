module

public import MandelbrotArea.RadialSumPairGrowth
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
# Positivity of every coefficient of the translated moment polynomials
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

open scoped Classical

@[expose] public def translate (n j : ℕ) (x : ℝ) :=
  (∑ h : States n, ((x:ℂ) + (point h - 1))^j).re

public lemma at_one (n j : ℕ) : translate n j 1 = (joint n j:ℝ) := by
  simp only [translate,Complex.ofReal_one,add_sub_cancel,← joint_eq,Complex.ratCast_re]

public lemma at_zero (n j : ℕ) : 0 ≤ translate n j 0 := by
  induction n generalizing j with
  | zero =>
    simp [translate,point]
    cases j <;> simp
  | succ n ih =>
    have v (i : Pick n × States n) :
        point (splitStates n i) - 1 = increment n i.1 + (point i.2 - 1) := by
      rw [show point (splitStates n i) = increment n i.1 + point i.2 from next_point _ _]
      ring
    rw [translate,← Equiv.sum_comp (splitStates n) (fun h ↦ ((0:ℝ) + (point h - 1))^j)]
    simp only [Complex.ofReal_zero,zero_add,v,add_pow]
    rw [Finset.sum_comm,Complex.re_sum]
    apply Finset.sum_nonneg
    intro k _
    have e :
        (∑ i : Pick n × States n, increment n i.1 ^ k * (point i.2 - 1) ^ (j-k) *
          (j.choose k:ℂ)) =
        (localMoment n k:ℂ) * (∑ h : States n, (point h - 1) ^ (j-k)) * (j.choose k:ℂ) := by
      rw [local_eq,Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum,Finset.sum_mul]
    rw [e]
    simp only [Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,mul_zero,sub_zero]
    have d := ih (j-k)
    simp only [translate,Complex.ofReal_zero,zero_add] at d
    exact mul_nonneg (mul_nonneg (by exact_mod_cast local_nonneg n k) d)
      (Nat.cast_nonneg _)

@[expose] public def weightAt (n j k : ℕ) :=
  (j.choose k:ℝ) * translate n (j-k) 0

public lemma weight_pos (n j k : ℕ) : 0 ≤ weightAt n j k :=
  mul_nonneg (Nat.cast_nonneg _) (at_zero _ _)

public theorem expansion (n j : ℕ) (x : ℝ) :
    translate n j x = ∑ k ∈ Finset.range (j+1), weightAt n j k * x^k := by
  rw [translate]
  simp only [add_pow]
  rw [Finset.sum_comm,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  simp only [weightAt,translate,Complex.ofReal_zero,zero_add,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
    Complex.natCast_im,mul_zero,zero_mul,sub_zero]
  ring

public lemma weight_sum (n j : ℕ) :
    ∑ k ∈ Finset.range (j+1), weightAt n j k = (joint n j:ℝ) := by
  rw [← at_one,expansion]
  simp

public lemma weight_first (n j : ℕ) :
    ∑ k ∈ Finset.range (j+1+1), weightAt n (j+1) k * k =
      (j+1:ℝ) * (joint n j:ℝ) := by
  rw [Finset.sum_range_succ',Nat.cast_zero,mul_zero,add_zero,
    ← weight_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightAt,weightAt,Nat.succ_sub_succ_eq_sub]
  have e := congrArg (fun a : ℕ ↦ (a:ℝ)) (Nat.add_one_mul_choose_eq j k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  push_cast
  linear_combination -translate n (j-k) 0 * e

public theorem translate_le (n j : ℕ) (h : 0 ≤ x) :
    translate n j x ≤ (count n:ℝ) * (x + volume.real attracting / π)^j := by
  rw [translate]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _h : States n, (x + volume.real attracting / π)^j := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_of_nonneg h]
      exact add_le_add le_rfl ((below u).trans (by linarith [budget_le n]))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]

end TracePair

end
end MandelbrotArea.Periods.RadialSum
