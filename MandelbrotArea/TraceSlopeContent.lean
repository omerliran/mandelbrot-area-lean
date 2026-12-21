module

public import MandelbrotArea.TraceSlopeCommon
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

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Finite additivity suffices for local lower bounds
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
namespace Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

/-- Limits on sets are used only for finite disjoint unions. -/
@[expose] public def content (J : Ultrafilter ℕ) (F : ℕ → Measure P) (X : Set P) :=
  (J.map (fun n ↦ F n X)).lim

public lemma content_limit (J : Ultrafilter ℕ) (F : ℕ → Measure P) (X : Set P) :
    Tendsto (fun n ↦ F n X) (J : Filter ℕ) (𝓝 (content J F X)) :=
  (J.map (fun n ↦ F n X)).le_nhds_lim

public lemma increasing (J : Ultrafilter ℕ) (F : ℕ → Measure P) (e : X ⊆ Y) :
    content J F X ≤ content J F Y :=
  le_of_tendsto_of_tendsto' (content_limit J F X) (content_limit J F Y) (fun _ ↦ measure_mono e)

public lemma separate_sets (J : Ultrafilter ℕ) (F : ℕ → Measure P)
    (d : Disjoint X Y) (g : MeasurableSet Y) (u : X ∪ Y ⊆ O) :
    content J F X + content J F Y ≤ content J F O := by
  refine le_of_tendsto_of_tendsto' ((content_limit J F X).add (content_limit J F Y))
    (content_limit J F O) ?_
  intro n
  rw [← measure_union d g]
  exact measure_mono u

@[expose] public def lower (J : Ultrafilter ℕ) (F : ℕ → Measure P) (ν : Measure P) (X : Set P) :=
  ∀ O ⊆ X, IsOpen O → ν O ≤ content J F O

public lemma lower_empty (J : Ultrafilter ℕ) (F : ℕ → Measure P) (ν : Measure P) :
    lower J F ν ∅ := by
  rintro O h _
  simp [subset_empty_iff.mp h]
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
