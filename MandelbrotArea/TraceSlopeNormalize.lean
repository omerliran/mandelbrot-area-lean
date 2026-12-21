module

public import MandelbrotArea.TraceSlopeGlue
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
# Extend the directional measures to coefficients of arbitrary size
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

@[expose] public def normalizer (e : P) := ‖e‖ + 1
@[expose] public def unit (e : P) := ((normalizer e:ℂ)⁻¹) • e

public lemma large (e : P) : 0 < normalizer e := by unfold normalizer; positivity

public lemma inside (e : P) : ‖unit e‖ ≤ 1 := by
  rw [unit,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (large e).le,
    inv_mul_le_iff₀ (large _),mul_one]
  exact le_add_of_nonneg_right zero_le_one

@[expose] public def factor (e : P) := ENNReal.ofReal ((normalizer e)^2)

@[expose] public def limitMeasure (V : Family) (e : P) : Measure P :=
  factor e • (V _ (inside e) : Measure P)

public lemma scaled (e : P) (n : ℕ) (p : P) :
    ENNReal.ofReal (portion e n p) =
    factor e * ENNReal.ofReal (portion (unit e) n p) := by
  have a : ((normalizer e):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (large e).ne'
  have b : e = (normalizer e:ℂ) • unit e := (smul_inv_smul₀ a e).symm
  have t : fderiv ℂ (poly n) p e =
      (normalizer e:ℂ) • fderiv ℂ (poly n) p (unit e) :=
    (congrArg (fderiv ℂ (poly n) p) b).trans (map_smul ..)
  rw [factor,← ENNReal.ofReal_mul (by positivity),portion_eq,portion_eq,t,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (large e).le]
  congr 1
  ring

public lemma recover (e : P) (n : ℕ) (b : MeasurableSet K) :
    Directional.sequence e n K = factor e * (component (inside e) n : Measure P) K := by
  change Directional.sequence e n K = factor e * Directional.sequence (unit e) n K
  rw [sequence_apply _ _ b,sequence_apply _ _ b,
    ← lintegral_const_mul' _ _ (show factor e ≠ ∞ by unfold factor;finiteness)]
  exact lintegral_congr (scaled e n)
end Slope
end Tube

end
end MandelbrotArea.Periods.Backward
