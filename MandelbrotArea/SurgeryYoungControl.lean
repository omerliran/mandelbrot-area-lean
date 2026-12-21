module

public import MandelbrotArea.SurgeryShadowAffine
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
/-!
# Finite interval controls for the Euler recurrence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

/-- A size on intervals. A single step may account for the full
size while the intervals strictly to its left and right are smaller. -/
public structure Gauge (J : ℕ → ℕ → ℝ) (n : ℕ) (τ : ℝ) : Prop where
  nonneg : ∀ i j, i ≤ j → j ≤ n → 0 ≤ J i j
  mono : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → l ≤ n → J j k ≤ J i l
  split : ∀ i j, i < j → j ≤ n →
    ∃ k, i ≤ k ∧ k < j ∧ J i k ≤ τ*J i j ∧ J (k+1) j ≤ τ*J i j

@[expose] public def inc (A : ℕ → ℂ → ℂ) (i j : ℕ) (z : ℂ) := A j z - A i z

public structure Field (A : ℕ → ℂ → ℂ) (J : ℕ → ℕ → ℝ) (n : ℕ) (η : ℝ) : Prop where
  size : ∀ i j, i ≤ j → j ≤ n → ∀ z, ‖z‖ ≤ 1 →
    ‖inc A i j z‖ ≤ J i j * (‖z‖+η)
  lip : ∀ i j, i ≤ j → j ≤ n → ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖inc A i j x - inc A i j y‖ ≤ J i j * ‖x-y‖

@[expose] public def Euler (A : ℕ → ℂ → ℂ) (Z : ℕ → ℂ) (n : ℕ) : Prop :=
  ∀ i < n, Z (i+1) = Z i + inc A i (i+1) (Z i)

@[expose] public def rest (A : ℕ → ℂ → ℂ) (Z : ℕ → ℂ) (i j : ℕ) :=
  Z j - Z i - inc A i j (Z i)

public lemma identity (h : Euler A₁ Z n) (e : k < n) (i j : ℕ) :
    rest A₁ Z i j = rest A₁ Z i k + rest A₁ Z (k+1) j +
      (inc A₁ k (k+1) (Z k)-inc A₁ k (k+1) (Z i)) +
      (inc A₁ (k+1) j (Z (k+1))-inc A₁ (k+1) j (Z i)) := by
  unfold rest inc
  rw [h k e,inc]
  ring
end Young

end
end MandelbrotArea.Periods.Surgery
