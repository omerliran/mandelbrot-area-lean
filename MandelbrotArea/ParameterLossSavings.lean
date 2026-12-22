module

public import MandelbrotArea.ParameterLossCut
public import MandelbrotArea.ParameterLossStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Summable errors with arbitrarily small leading constant
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

public lemma rescale (p : 0 < L) (h : 1/(L*√(n+1)) ≤ 2*(1/2:ℝ)^m)
    (T : Set ℂ) (x : ℂ) :
    2*cost T m x ≤ √(n+1) * (4*L*normalized T m x) := by
  have t := (div_le_iff₀ (by positivity : 0 < L*√(n+1))).mp h
  unfold normalized
  linarith only [mul_le_mul_of_nonneg_right t (cost_nonneg T m x)]

public theorem majorize (h : 1 ≤ L) :
    ∀ᵐ x : ℂ ∂volume, x ∈ M → ∃ e : ℕ → ℝ, Summable e ∧ (∀ i, 0 ≤ e i) ∧
      ∀ᶠ i in atTop, level (i+1) x ≤ level i x +
        2*(1/(L*√(i+1))) + √(i+1)*e i := by
  choose m p s t using choose_power h
  filter_upwards [sum_cost (m:=m) later, avoid_one later] with x a b hx
  refine ⟨_, a.mul_left (4*L), fun i ↦ mul_nonneg (by linarith) (normalized_nonneg _ _ _), ?_⟩
  filter_upwards [b] with i j
  exact (accumulate hx j (p i)).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (s i) (by norm_num)))
    (rescale (by linarith) (t i) _ _))
end Loss
end
end MandelbrotArea.Periods
