module

public import MandelbrotArea.RadialSumQuadraticBendTail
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
# A tail bound using only the areas of the selected children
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

variable {M : ℝ}

@[expose] public def offspring (U : ↑components) (S : Finset Turn) :=
  ∑ v ∈ S, volume.real (target (U,v)).val

public lemma squared_cost (U : ↑components) (S : Finset Turn) :
    (∑ v ∈ S, ‖(chart (target (U,v))).2‖^2) ≤ 2*(offspring U S/π) := by
  unfold offspring
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have y := localArea_le (target (U,v))
  rw [localArea,energy] at y
  field_simp
  linarith only [y,mul_nonneg Real.pi_pos.le
    (sq_nonneg ‖(chart (target (U,v))).1‖)]

public lemma cross_cost (U : ↑components) (t : 0 < q)
    (S : Finset Turn) (a : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, ratio v * ‖(chart (target (U,v))).2‖) ≤
    Real.sqrt (offspring U S/π)/(q:ℝ) := by
  have u := Finset.sum_mul_sq_le_sq_mul_sq S ratio
    (fun v ↦ ‖(chart (target (U,v))).2‖)
  have c := denominator_tail (show 0 < 2 by decide) t S a
  have d : (∑ v ∈ S, ratio v^2) ≤ 1/(2*(q:ℝ)^2) := by
    simp_rw [ratio_power]
    simpa using c
  have r : 0 ≤ offspring U S := by unfold offspring; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt (by positivity)]
  refine u.trans ((mul_le_mul d (squared_cost U S) (by positivity) (by positivity)).trans_eq ?_)
  field_simp

public lemma offspring_le (U : ↑components) (S : Finset Turn) :
    offspring U S ≤ volume.real attracting := by
  let F := fun v : Turn ↦ target (U,v)
  have e : Injective F := fun _ _ y ↦ congrArg Prod.snd (distinct y)
  have h := component_total.summable.sum_le_tsum (S.image F) (fun _ _ ↦ by positivity)
  rw [Finset.sum_image e.injOn,component_total.tsum_eq] at h
  exact h

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
