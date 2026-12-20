module

public import MandelbrotArea.RadialSumQuadraticLinear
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite estimates at one exact order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

public theorem denominator_count (e : 0 < q)
    (S : Finset Turn) (h : ∀ v ∈ S, orderOf v.val = q) :
    (S.card:ℝ) ≤ q := by
  have a : S.card ≤ (nontrivial q).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro v hv
    exact (power e).mpr ⟨v.property,dvd_of_eq (h v hv)⟩
  have t := sum_turns e (fun _ ↦ 1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at t
  exact (Nat.cast_le.mpr a).trans (by linarith only [t])

public lemma step_cost (u : 0 < p) (t : 0 < n) :
    1/((n:ℝ)+1)^(p+1) + 1/((p:ℝ)*((n:ℝ)+1)^p) ≤ 1/((p:ℝ)*(n:ℝ)^p) := by
  have y : 1+(p:ℝ)/((n:ℝ)+1) ≤ (((n:ℝ)+1)/(n:ℝ))^p := by
    rw [show ((n:ℝ)+1)/(n:ℝ) = 1+1/(n:ℝ) by field_simp]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]) p)
    rw [mul_one_div]
    gcongr
    linarith
  rw [div_pow] at y
  rw [pow_succ]
  field_simp at y ⊢
  linarith only [y]

public lemma denominator_cost (u : 0 < p) (t : 0 < n)
    (S : Finset Turn) (h : ∀ v ∈ S, orderOf v.val = n+1) :
    (∑ v ∈ S, discount (p+2) v) + 1/((p:ℝ)*((n:ℝ)+1)^p) ≤ 1/((p:ℝ)*(n:ℝ)^p) := by
  have d := denominator_count (by omega) S h
  rw [Nat.cast_succ] at d
  have k : (∑ v ∈ S, discount (p+2) v) = S.card * (1/((n:ℝ)+1)^(p+2)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [discount,h _ hv,Nat.cast_succ]
  rw [k]
  refine (add_le_add_left ?_ _).trans (step_cost u t)
  refine (mul_le_mul_of_nonneg_right d (by positivity)).trans_eq ?_
  rw [pow_succ _ (p+1)]
  field_simp

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
