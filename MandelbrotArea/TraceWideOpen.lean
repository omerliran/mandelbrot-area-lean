module

public import MandelbrotArea.TraceWideRatio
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Open finite tests in joint space
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def Single (c z : ℂ) (h : ℕ) :=
  ∀ i j : Fin (depth h), i = j ∨ (scale h)^4096 < ‖(quad c)^[i.val] z‖ ∨
    (scale h)^4096 < ‖(quad c)^[j.val] z‖

@[expose] public def Ready (c z : ℂ) (h : ℕ) (i : Slot h) :=
  (∀ k : Fin (length h i), (scale h)^128 < ‖(quad c)^[k.val] z‖) ∧
  1 < loss h (order h i) * ‖mulAt c z (length h i)‖ ∧
  ‖response c z (length h i)‖ < total h * ‖mulAt c z (length h i)‖ ∧
  (i = none ∨ ‖(quad c)^[length h i] z‖ < cap h i)

/-- All tests are open in the two variables. An orbit outside the
closed box of allowed iterates cannot contribute to the integral. -/
@[expose] public def Good (h : ℕ) := {p : ℂ × ℂ |
  ¬ Confined p.1 p.2 (depth h) ∨
    (Single p.1 p.2 h ∧ ∃ i : Slot h, Ready p.1 p.2 h i)}

public lemma single_open (h : ℕ) :
    IsOpen {p : ℂ × ℂ | Single p.1 p.2 h} := by
  simp only [Single,ofPred_forall,ofPred_or]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_const.union ((isOpen_lt continuous_const (joint i.val).norm).union
      (isOpen_lt continuous_const (joint j.val).norm))

public lemma ready_open (h : ℕ) (i : Slot h) :
    IsOpen {p : ℂ × ℂ | Ready p.1 p.2 h i} := by
  have A : IsOpen {p : ℂ × ℂ | ∀ k : Fin (length h i),
      (scale h)^128 < ‖(quad p.1)^[k.val] p.2‖} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (joint k.val).norm
  have B := (vertical (length h i)).norm
  refine A.inter ((isOpen_lt continuous_const (continuous_const.mul B)).inter
    ((isOpen_lt (horizontal _).norm (continuous_const.mul B)).inter ?_))
  change IsOpen {p : ℂ × ℂ | i = none ∨ ‖(quad p.1)^[length h i] p.2‖ < cap h i}
  rw [ofPred_or]
  exact isOpen_const.union (isOpen_lt (joint _).norm continuous_const)

public theorem good_open (h : ℕ) : IsOpen (Good h) := by
  have A : IsClosed {p : ℂ × ℂ | Confined p.1 p.2 (depth h)} := by
    simp only [Confined,ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le (joint i).norm continuous_const
  rw [Good,ofPred_or]
  refine A.isOpen_compl.union ((single_open h).inter ?_)
  change IsOpen {p : ℂ × ℂ | ∃ i : Slot h, Ready p.1 p.2 h i}
  rw [ofPred_exists]
  exact isOpen_iUnion (ready_open h)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
