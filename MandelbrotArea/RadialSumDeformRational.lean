module

public import MandelbrotArea.RadialSumDeformEvaluation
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
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Rational continuation of inverse moments in the relative chart parameter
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

open LogMean.Post.Laurent (RationalOn Q q_iff q_two q_nat)

@[expose] public def domain : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 4}

public lemma domain_open : IsOpen domain :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

public lemma small (h : Inside z) : z ∈ domain := ⟨h.1,h.2.trans_lt (by norm_num)⟩

public lemma continuation (h : RationalOn domain f) : AnalyticOnNhd ℂ f domain := by
  obtain ⟨A,D,u⟩ := h
  intro z t
  have b : AnalyticAt ℂ (fun z : ℂ ↦ z) z := analyticAt_id
  refine ((b.aeval_polynomial A).fun_div (b.aeval_polynomial D) (u z t).1).congr ?_
  filter_upwards [domain_open.eventually_mem t] with w e
  exact (u w e).2.symm

public lemma unscaled (h : RationalOn domain (fun z ↦ f z / (π:ℂ))) :
    AnalyticOnNhd ℂ f domain := by
  have e : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  intro z t
  refine ((continuation h z t).fun_mul (analyticAt_const (v:=(π:ℂ)))).congr ?_
  filter_upwards with w
  exact div_mul_cancel₀ _ e

public lemma scale_rational (j : ℕ) : Rotation.scale j / (π:ℂ) ∈ Q := by
  rw [Rotation.scale,div_right_comm,neg_div,div_self (by exact_mod_cast Real.pi_ne_zero)]
  exact Q.div_mem (Q.neg_mem Q.one_mem) (Q.add_mem (q_nat _) Q.one_mem)

public lemma ratio_rational (n : ℕ) : RationalOn domain (fun z ↦ ratio z n) :=
  (RationalOn.input.div (RationalOn.const (z:=4) (by simp)) (fun _ _ ↦ by norm_num)).pow n

public lemma rational_series {A : ℕ → ℂ} (u : 0 < n) (h : ∀ k, A k ∈ Q) (d : ℕ) :
    RationalOn domain (fun z ↦ evaluate d A (ratio z n)) := by
  have b : ∀ z ∈ domain, 1-ratio z n ≠ 0 := by
    intro z e
    apply sub_ne_zero.mpr
    intro i
    have y := ratio_small u e.2
    rw [← i,norm_one] at y
    exact y.false
  have t := ((RationalOn.const Q.one_mem).sub (ratio_rational n))
  induction d generalizing A with
  | zero =>
    simp only [evaluate,← div_eq_mul_inv]
    exact (RationalOn.const (h 0)).div t b
  | succ d ih =>
    simp only [evaluate,← div_eq_mul_inv]
    exact ((RationalOn.const (h 0)).add ((ratio_rational n).mul
      (ih (A:=delta A) (fun _ ↦ Q.sub_mem (h _) (h _))))).div t b

public lemma selected_rational (d j k : ℕ) :
    selected d (Rotation.shift j 1) (regular j 1) k ∈ Q := by
  have t : coeff (regular j 1) k ∈ Q := by
    rw [main_coeff]
    exact Q.div_mem (Q.mul_mem (Q.pow_mem q_two _) (q_nat _)) (Q.pow_mem q_two _)
  rw [selected]
  split
  · rw [energy,LogMean.Common.rational_conj t]
    exact Q.mul_mem (Q.mul_mem (Q.sub_mem (q_nat _) (q_nat _)) t) t
  exact Q.zero_mem

public lemma polar_rational (j p d : ℕ) :
    RationalOn domain (fun z ↦ polar j p d (z^p)) := by
  by_cases h : p = 1
  · subst p
    unfold polar principal
    refine RationalOn.sum _ (fun k z ↦ (z^1)^k / (z^1)^Rotation.shift j 1 *
      selected d (Rotation.shift j 1) (regular j 1) k) fun k _ ↦ ?_
    exact (((RationalOn.input.pow 1).pow k).div ((RationalOn.input.pow 1).pow _)
      (fun _ e ↦ pow_ne_zero _ (pow_ne_zero _ e.1))).mul (RationalOn.const (selected_rational _ _ _))
  simp only [polar,principal,Rotation.shift,ite_eq_right h,zero_add,Finset.sum_range_one,
    selected,energy,Nat.cast_zero,sub_zero,zero_mul,ite_self,mul_zero]
  exact RationalOn.const Q.zero_mem

public lemma boundary_rational (j n : ℕ) :
    RationalOn domain (fun z ↦ boundary j n z / (π:ℂ)) := by
  simp only [boundary,Finset.sum_div,
    show ∀ a b c : ℂ, a*(b*c)/π = a*((b/π)*c) by intros; ring]
  refine RationalOn.sum _ (fun p z ↦ Rotation.coefficient p (n/p) *
    (Rotation.scale j / (π:ℂ) * polar j p (n/p) (z^p))) fun p _ ↦ ?_
  exact (RationalOn.const (rational_coefficient _ _)).mul
    ((RationalOn.const (scale_rational j)).mul (polar_rational _ _ _))

public lemma result_rational (j n : ℕ) :
    RationalOn domain (fun z ↦ result j n z / (π:ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp only [result,↓reduceIte,zero_div]
    exact RationalOn.const Q.zero_mem
  simp only [result,ite_eq_right h.ne',add_div,
    show ∀ a b c : ℂ, a*b*c/π = (a*(b/π))*c by intros; ring]
  exact (boundary_rational j n).add
    ((RationalOn.const (Q.mul_mem (rational_weight n) (scale_rational j))).mul
      ((ratio_rational n).mul (rational_series h (rational_sequence j n) _)))

public theorem inverse_rational (j : ℕ) :
    RationalOn domain (fun z ↦ inverseValue j z / (π:ℂ)) := by
  simp only [inverseValue,Finset.sum_div]
  exact RationalOn.sum _ (fun n z ↦ result j n z / (π:ℂ)) (fun _ _ ↦ result_rational _ _)

public theorem inverse_analytic (j : ℕ) : AnalyticOnNhd ℂ (inverseValue j) domain :=
  unscaled (inverse_rational j)

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
