module

public import MandelbrotArea.RadialSumQuadraticInvariant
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
# One bound at all angles of a fixed parent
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

variable {A : Set ℂ} {C D L : ℝ}

/-- Exact orders tend to infinity outside finite sets of angles. -/
public lemma order_limit :
    Tendsto (fun v : Turn ↦ (orderOf v.val:ℝ)) cofinite atTop := by
  apply Filter.tendsto_atTop.mpr
  intro a
  have z := (discount_sum (show 3 ≤ 3 by decide)).summable.tendsto_cofinite_zero
  let b := max 1 a
  have p : 0 < b := one_pos.trans_le (le_max_left _ _)
  filter_upwards [z.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/b^3))] with v h
  change 1/(orderOf v.val:ℝ)^3 < 1/b^3 at h
  have t := turn_order_pos v
  by_contra! e
  exact h.not_ge (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ t.le (e.le.trans (le_max_right _ _)) 3))

@[expose] public def Linear (U : ↑components) (B : ℝ) :=
  ∀ v : Turn, ‖invariant U v‖ ≤ B*(orderOf v.val:ℝ)

public theorem bounded_order (b : 0 < L) (u : InverseEstimate U A L)
    (hc : 0 < C) (hd : 0 < D) (a : ChartOn U A (region C D)) :
    ∀ᶠ v : Turn in cofinite,
      ‖invariant U v‖ ≤ coefficientBound U L*(orderOf v.val:ℝ) := by
  have t : 0 < (period U:ℝ) := by exact_mod_cast period_pos U
  have d := order_limit.const_mul_atTop t
  have f := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp order_limit).const_mul_atTop t
  filter_upwards [f.eventually_ge_atTop C,d.eventually_ge_atTop (16*D)] with v x y
  obtain ⟨_,h⟩ := contact U v
  rw [invariant_eq h]
  exact region_bound h b u hc hd a x y

public theorem linear_of_region (b : 0 < L) (u : InverseEstimate U A L)
    (hc : 0 < C) (hd : 0 < D) (a : ChartOn U A (region C D)) :
    ∃ B > 0, Linear U B := by
  have y := eventually_cofinite.mp (bounded_order b u hc hd a)
  obtain ⟨M,t⟩ := (y.image fun v ↦ ‖invariant U v‖/(orderOf v.val:ℝ)).bddAbove
  refine ⟨max 1 (max M (coefficientBound U L)),one_pos.trans_le (le_max_left _ _),?_⟩
  intro v
  rw [← div_le_iff₀ (turn_order_pos v)]
  apply le_max_of_le_right
  by_cases h : ‖invariant U v‖ ≤ coefficientBound U L*(orderOf v.val:ℝ)
  · exact le_max_of_le_right ((div_le_iff₀ (turn_order_pos v)).mpr h)
  exact le_max_of_le_left (t ⟨v,h,rfl⟩)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
