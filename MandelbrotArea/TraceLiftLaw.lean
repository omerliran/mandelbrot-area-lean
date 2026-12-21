module

public import MandelbrotArea.TraceLiftOpen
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
# The vertical measure over the Mandelbrot set is the landing distribution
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

/-- The common vertical limit on M is one eighth of the external
angle lift. The angle interval has length 2π. -/
public theorem law (H : System μ V) :
    angular = (8:ℝ≥0∞) • (vert V).restrict over := by
  refine Measure.ext_of_generateFrom_of_iUnion {s : Set P | IsOpen s}
    (fun _ : ℕ ↦ (Set.univ : Set P))
    (BorelSpace.measurable_eq (α:=P)) isPiSystem_isOpen (by
      apply eq_univ_of_forall
      exact fun _ ↦ mem_iUnion.mpr ⟨0,mem_univ _⟩)
    (fun _ ↦ show IsOpen (univ : Set P) from isOpen_univ) (fun _ ↦ measure_ne_top _ _) ?_
  intro O v
  rw [Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top angular O)
    (ENNReal.mul_ne_top (by norm_num : (8:ℝ≥0∞) ≠ ∞) (measure_ne_top ((vert V).restrict over) O))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  exact open_mass H v

public theorem test (H : System μ V) (g : Measurable φ) :
    (∫ x, φ (endpoint x) ∂rays) = 8 * ∫ p in over, φ p ∂vert V := by
  rw [← integral_map measurable_endpoint.aemeasurable g.aestronglyMeasurable]
  change (∫ p, φ p ∂angular) = _
  rw [law H,integral_smul_measure,ENNReal.toReal_ofNat,smul_eq_mul]

public theorem preimage (H : System μ V) (b : MeasurableSet K) :
    rays (endpoint ⁻¹' K) = 8 * vert V (K ∩ over) := by
  rw [← Measure.map_apply measurable_endpoint b]
  change angular K = _
  rw [law H,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply b]

public theorem transport (H : System μ V) (b : MeasurableSet K) :
    rays.real (endpoint ⁻¹' K) = 8 * (vert V).real (K ∩ over) := by
  rw [measureReal_def,preimage H b,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  rfl
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
