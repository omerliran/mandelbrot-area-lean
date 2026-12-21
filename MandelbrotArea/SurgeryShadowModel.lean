module

public import MandelbrotArea.SurgeryShadowFlow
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
# From finite comparison data to the normalized equation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}

/-- A finite comparison orbit. All equalities and inequalities involve
only the proposed data, the parameter, and their one-step residuals. -/
public structure Model (a : ℂ) (n : ℕ) (X D G E : ℕ → ℂ) : Prop where
  nonzero : ∀ i ≤ n, D i ≠ 0
  initial : ‖a-X 0‖ ≤ ‖D 0‖/1024
  scale : ∀ i < n, D (i+1) = 2*X i*D i
  factor : ∀ i < n, D (i+1) * G i = (D i)^2
  miss : ∀ i < n, quad a (X i) = X (i+1) + D (i+1)*E i
  bounds : Bounds G E n

@[expose] public def error (X D Y : ℕ → ℂ) (i : ℕ) := (Y i-X i)/(D i)

public lemma Model.recovers (h : Model a n X D G E) (Y : ℕ → ℂ) (b : i ≤ n) :
    Y i = X i + D i * error X D Y i := by
  rw [error,mul_div_cancel₀ _ (h.nonzero i b)]
  ring

public theorem Model.follows (h : Model a n X D G E)
    (T : ∀ i, j ≤ i → i < n → Y (i+1) = quad a (Y i)) :
    Follows G E (error X D Y) j n := by
  intro i p q
  rw [error,div_eq_iff (h.nonzero _ q),T i p q]
  have A := h.recovers Y q.le
  have V := h.miss _ q
  change (Y i)^2 + a - X (i+1) = _
  change (X i)^2+a = _ at V
  generalize error X D Y i = z at A ⊢
  rw [A]
  linear_combination V - z*(h.scale i q) - z^2*(h.factor i q)
end Shadow

end
end MandelbrotArea.Periods.Surgery
