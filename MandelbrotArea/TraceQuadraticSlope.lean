module

public import MandelbrotArea.TraceQuadraticSquares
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

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Measurability and density of every recovered direction
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Form
open Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p a₁ a₂ a₃ a₄ : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

@[expose] public def slope (μ : Space) (V : Family) (p : P) := velocity (qform μ V p)

@[expose] public def extra (μ : Space) (V : Family) (p : P) :=
  ENNReal.ofReal (remainder (qform μ V p))

public lemma slope_borel (μ : Space) (V : Family) : Measurable (slope μ V) := by
  have v := qform_measurable μ V
  have t (e : P) : Measurable (fun p ↦
      -(qform μ V p e - qform μ V p (1,0) - qform μ V p (0,1)) /
      (2 * qform μ V p (0,1))) :=
    (((v e).sub (v _)).sub (v _)).neg.div (measurable_const.mul (v _))
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    ((t (1,1)).prodMk (t (1,Complex.I)))

public lemma extra_borel (μ : Space) (V : Family) : Measurable (extra μ V) :=
  ((qform_measurable μ V (1,0)).sub
    ((qform_measurable μ V (0,1)).mul ((slope_borel μ V).norm.pow_const 2))).ennreal_ofReal

public lemma result_ac (H : System μ V) (e : P) : (result V e : Measure P) ≪ (μ : Measure P) := by
  rw [result_eq,limitMeasure]
  exact (Measure.absolutelyContinuous_of_le_smul le_rfl).trans
    (Measure.absolutelyContinuous_of_le (H.repr _ (inside e)).dominated)

public theorem result_density (H : System μ V) (e : P) :
    (μ : Measure P).withDensity (fun p ↦ ENNReal.ofReal (qform μ V p e)) =
      (result V e : Measure P) := by
  let ν : Measure P := result V e
  refine Eq.trans (withDensity_congr_ae ?_) (ν.withDensity_rnDeriv_eq _ (result_ac H e))
  filter_upwards [ν.rnDeriv_lt_top (μ : Measure P)] with p u
  exact ENNReal.ofReal_toReal u.ne
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
