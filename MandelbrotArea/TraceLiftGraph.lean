module

public import MandelbrotArea.TraceLiftProjection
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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The Borel slope on the space of external angles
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
namespace Lift
open Compare
open Faber.Harmonic (angles)
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {φ ψ : P → ℝ} {p : P} {χ : ℂ → ℝ}
variable {ν : Measure P}

public lemma inside : over ⊆ Wide.domain := by
  intro p hp
  have A : ‖p.1‖ ≤ 2 := critical_bound hp.1 0
  exact mem_ball_zero_iff.mpr (A.trans_lt (by norm_num))

public theorem lift_integral {F : P → ℝ≥0∞} (H : System μ V) (v : Measurable F)
    (b : MeasurableSet K) :
    (∫⁻ x in endpoint ⁻¹' K, F (endpoint x) ∂rays) =
      8 * ∫⁻ p in K ∩ over, F p ∂vert V := by
  rw [← setLIntegral_map b v measurable_endpoint]
  change (∫⁻ p in K, F p ∂angular) = _
  rw [law H,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,Measure.restrict_restrict b]

/-- The slope on the landing space, before identifying its angular coefficients. -/
@[expose] public def slope (μ : Space) (V : Family) (x : ℂ × ℝ) :=
  Form.slope μ V (endpoint x)

public theorem borel (μ : Space) (V : Family) : Measurable (slope μ V) :=
  (Form.slope_borel μ V).comp measurable_endpoint

public theorem directions (H : System μ V) (e : P) (b : MeasurableSet K) :
    (∫⁻ x in endpoint ⁻¹' K, ENNReal.ofReal (‖e.2-e.1*slope μ V x‖^2) ∂rays) =
      8 * Slope.limitMeasure V e (K ∩ over) := by
  rw [Form.on_sets H e (b.inter measurable_over) (inter_subset_right.trans inside)]
  exact lift_integral H (Form.square_measurable μ V e) b

public theorem horizontal (H : System μ V) (b : MeasurableSet K) :
    (∫⁻ x in endpoint ⁻¹' K, ENNReal.ofReal (‖slope μ V x‖^2) ∂rays) =
      8 * horiz V (K ∩ over) := by
  rw [Form.horizontal_mass H (b.inter measurable_over) (inter_subset_right.trans inside)]
  exact lift_integral H ((Form.slope_borel μ V).norm.pow_const 2).ennreal_ofReal b
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
