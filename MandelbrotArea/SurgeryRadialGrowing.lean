module

public import MandelbrotArea.SurgeryRadialVariable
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



/-!
# Allowing the Beltrami bounds of straightening copies to approach one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

open Renorm

/-- The family may have distortion growing with its index. -/
public theorem growing_copies (g : ℕ → ℂ ≃ₜ ℂ) (k : ℕ → ℝ) (t : ℕ → ℕ)
    (v : Injective fun j ↦ g j 0) (u : ∀ j, c ∈ g j '' ball (0:ℂ) (5/2))
    (a : ∀ j, ∀ w ∈ ball (0:ℂ) (1/4), Straightens (g j w) (t j) w)
    (p : ∀ j, 0 ≤ k j) (q : ∀ j, k j < 1) (r : ∀ j, Approx (k j) (g j))
    (w : ∀ j, price * ratio (k j) ≤ B + Real.log ((j:ℝ)+1)) : Ample c :=
  variable_coverage g (fun j ↦ ratio (k j)) v (fun j ↦ mark (u j) (a j))
    (fun j ↦ (r j).limit (p j) (q j)) w

public theorem logarithm_necessary (e : ¬ Ample c) (g : ℕ → ℂ ≃ₜ ℂ)
    (D : ℕ → ℝ) (v : Injective fun j ↦ g j 0) (s : ∀ j, Mark c (g j))
    (t : ∀ j, Limit (D j) (g j)) (B : ℝ) :
    ∃ j : ℕ, B + Real.log ((j:ℝ)+1) < price * D j := by
  by_contra! l
  exact e (variable_coverage g D v s t l)
end Copies
end
end MandelbrotArea.Periods.Surgery
