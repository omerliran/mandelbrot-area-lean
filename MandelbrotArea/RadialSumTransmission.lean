module

public import MandelbrotArea.RadialSumChannels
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
/-!
# Closed transmission factors for all pairs of Taylor orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open scoped Classical

/-- Local and inherited terms paired before any rearrangement. -/
@[expose] public def paired (U : ↑components) (t : Mode) :=
  (diag t - 1) * entry t U - incomingPart t U

public lemma incoming_sum (U : ↑components) :
    HasSum (fun t ↦ incomingPart t U) (Function.extend target send (fun _ ↦ 0) U) := by
  by_cases e : U ∈ range target
  · obtain ⟨⟨V,w⟩,rfl⟩ := e
    simp only [incomingPart,distinct.extend_apply,send,outgoing]
    by_cases h : V = first
    · simp [h]
    · simpa [h] using (defect_sum V (unit_norm w)).mul_left (weight w)
  simp [incomingPart,Function.extend_apply' _ _ _ e]

public lemma local_sum (U : ↑components) :
    HasSum (fun t ↦ (diag t - 1)*entry t U) (if U = first then 0 else nonlinear U 1) := by
  by_cases h : U = first
  · simp [entry,h]
  rw [ite_eq_right h]
  exact (defect_sum U norm_one).congr_fun fun t ↦ by rw [entry,ite_eq_right h,defect_one]

public theorem paired_total (U : ↑components) : HasSum (paired U) (correction U) := by
  have e := (local_sum U).sub (incoming_sum U)
  unfold paired
  rw [correction]
  by_cases h : U = first
  · subst U
    simpa [Function.extend_apply' _ _ _ first_not_target] using e
  simpa [h] using e

@[expose] public def rateFactor (t : Mode) :=
  (1-factor)*diag t + gram t.1 t.2 - 1

public theorem rate_zero : rateFactor (0,0) = 0 := by
  simp only [rateFactor,diag,gram,harmonic,divisorSum,factor,ite_true,
    Nat.cast_zero,zero_add,one_div,inv_one,mul_one,Nat.sub_zero]
  have p := positive
  field_simp
  ring

public theorem transmission (t : Mode) :
    HasSum (fun U ↦ paired U t) (rateFactor t * covariance t) := by
  have e := ((entries t).mul_left (diag t - 1)).sub (incoming_total t)
  convert e using 1
  · rfl
  rw [rateFactor]
  ring

public theorem rate_diagonal (i : ℕ) :
    rateFactor (i,i) = -(1-factor)*(i:ℝ)/(i+1) := by
  have b : harmonic 0 = factor := by
    rw [harmonic,divisorSum,ite_eq_left rfl,factor]
    have h := positive
    field_simp
  simp only [rateFactor,diag,gram,Nat.sub_self,zero_add,b,ite_true]
  field_simp
  ring

public theorem rate_off (h : i ≠ j) :
    rateFactor (i,j) = divisorSum (i-j+(j-i))/fourth - 2 := by
  simp [rateFactor,diag,h,gram,harmonic]
  ring

public theorem rate_negative (t : Mode) (h : t ≠ (0,0)) : rateFactor t < 0 := by
  rcases t with ⟨i,j⟩
  by_cases e : i = j
  · subst j
    have y : 0 < i := Nat.pos_of_ne_zero fun g ↦ h (by rw [g])
    rw [rate_diagonal,neg_mul,neg_div]
    have s := sub_pos.mpr factor_lt_one
    exact neg_neg_of_pos (by positivity)
  have a := hasSum_le (fun w : Turn ↦ show weight w * (w.val^(i-j+(j-i))).re ≤ weight w from by
      have t := Complex.re_le_norm (w.val^(i-j+(j-i)))
      rw [norm_pow,unit_norm,one_pow] at t
      exact mul_le_of_le_one_right (weight_nonnegative w) t)
    (cosines (i-j+(j-i))) weights
  simpa [rateFactor,diag,e,gram] using sub_neg.mpr (a.trans_lt factor_lt_one)

end Affine

end
end MandelbrotArea.Periods.RadialSum
