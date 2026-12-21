module

public import MandelbrotArea.TraceSlopeNormalize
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
# A common minorant on each open patch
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

public lemma limit_open (X : Set P) (x : IsOpen X) (f : ℕ → Space)
    (v : Tendsto f (J : Filter ℕ) (𝓝 μ)) :
    (μ : Measure P) X ≤ content J (fun n ↦ (f n : Measure P)) X := by
  by_contra! H
  obtain ⟨b,a,d⟩ := exists_between H
  have g := (content_limit J (fun n ↦ (f n : Measure P)) X).eventually_lt_const a
  exact d.not_ge (open_bound x v (g.mono (fun _ t ↦ t.le)))

public lemma below (d : (J : Filter ℕ) ≤ atTop)
    (u : ∀ e (v : ‖e‖ ≤ 1), Tendsto (component v) (J : Filter ℕ) (𝓝 (V e v)))
    (r : ν ≤ limitMeasure V (1,w)) (h : ℕ) (ε : ℝ) :
    lower J (fun n ↦ common n h ε) ν (patch h w ε) := by
  intro X s x
  refine (r X).trans ?_
  rw [limitMeasure,Measure.smul_apply,smul_eq_mul]
  have v := u _ (inside (1,w))
  refine (mul_le_mul_right (limit_open X x _ v) _).trans ?_
  have t := ENNReal.Tendsto.const_mul (content_limit J
    (fun n ↦ (component (inside (1,w)) n : Measure P)) X)
    (Or.inr (show factor (1,w) ≠ ∞ from ENNReal.ofReal_ne_top))
  refine le_of_tendsto_of_tendsto t (content_limit J (fun n ↦ common n h ε) X) ?_
  filter_upwards [(eventually_ge_atTop (2*depth h)).filter_mono d] with n l
  rw [← recover _ _ x.measurableSet]
  exact compare_patch l x.measurableSet s
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
