module

public import MandelbrotArea.RadialSumQuadraticMainDomain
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
# Linear growth from extension and the inverse disk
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

variable {v : Turn} {A : Set ℂ} {L C D : ℝ}

/-- Analytic input to the estimates below. Here L is the constant in
the inverse branch radius. No theorem below assumes a bound on the jet. -/
@[expose] public def InverseEstimate (U : ↑components) (A : Set ℂ) (L : ℝ) : Prop :=
  ∀ (v : Turn) (V : ↑components) (R : ℂ → ℂ),
    Contact U V v.val (orderOf v.val) R →
    ChartOn U A (ball 0 1 ∪ patch (period U) v) →
    Lift v R (L/(4*(period U:ℝ)*(orderOf v.val:ℝ)))

@[expose] public def coefficientBound (U : ↑components) (L : ℝ) :=
  16*Real.log 2*(period U:ℝ)/(π*L)

public theorem patch_bound (h : Contact U V v.val (orderOf v.val) R)
    (b : 0 < L) (u : InverseEstimate U A L)
    (s : ChartOn U A (ball 0 1 ∪ patch (period U) v)) :
    ‖remainder v R 1‖ ≤ coefficientBound U L*(orderOf v.val:ℝ) := by
  have a := period_pos U
  have t := turn_order_pos v
  have p : 0 < L/(4*(period U:ℝ)*(orderOf v.val:ℝ)) := by positivity
  have y := band_bound h p (by norm_num) (lift_band h p (u v V R h s))
  unfold coefficientBound
  field_simp at y ⊢
  linarith only [y]

public theorem primary_bound (h : Contact first V v.val (orderOf v.val) R)
    (b : 0 < L) (u : InverseEstimate first slit L) :
    ‖remainder v R 1‖ ≤ coefficientBound first L*(orderOf v.val:ℝ) :=
  patch_bound h b u (main_patch v)

public theorem region_bound (h : Contact U V v.val (orderOf v.val) R)
    (b : 0 < L) (u : InverseEstimate U A L)
    (hc : 0 < C) (hd : 0 < D) (a : ChartOn U A (region C D))
    (e₁ : C ≤ (period U:ℝ)*(orderOf v.val:ℝ)^2)
    (e₂ : 16*D ≤ (period U:ℝ)*(orderOf v.val:ℝ)) :
    ‖remainder v R 1‖ ≤ coefficientBound U L*(orderOf v.val:ℝ) :=
  patch_bound h b u (a.restrict (union_subset subset_union_left
    (patch_subset (period_pos U) hc hd e₁ e₂)))

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
