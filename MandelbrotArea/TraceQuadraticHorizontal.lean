module

public import MandelbrotArea.TraceQuadraticGraph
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
# Horizontal mass as the integral of the squared slope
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

public theorem on_sets (H : System μ V) (e : P) (b : MeasurableSet K) (a : K ⊆ Wide.domain) :
    limitMeasure V e K = ∫⁻ p in K, normSquare μ V e p ∂(vert V) := by
  have E := congrArg (fun t : Measure P ↦ t K) (graph H e)
  change (limitMeasure V e).restrict Wide.domain K =
    (((vert V).restrict Wide.domain).withDensity (normSquare μ V e)) K at E
  rw [Measure.restrict_apply b,inter_eq_self_of_subset_left a,withDensity_apply _ b,
    Measure.restrict_restrict b,inter_eq_self_of_subset_left a] at E
  exact E

public theorem horizontal_mass (H : System μ V) (b : MeasurableSet K) (a : K ⊆ Wide.domain) :
    horiz V K = ∫⁻ p in K, ENNReal.ofReal (‖slope μ V p‖^2) ∂(vert V) := by
  have E := on_sets H Directional.coord b a
  rw [← result_eq,agree H unit_coord] at E
  simpa only [horiz,normSquare,Directional.coord,one_mul,zero_sub,norm_neg] using E

public lemma tail_floor (H : System μ V) (b : MeasurableSet K) (a : K ⊆ Wide.domain)
    (r : 0 ≤ R) (p : ∀ z ∈ K, R ≤ ‖slope μ V z‖) :
    R^2 * (vert V).real K ≤ (horiz V).real K := by
  have X : ENNReal.ofReal (R^2) * vert V K ≤ horiz V K := by
    rw [horizontal_mass H b a,← setLIntegral_const]
    exact setLIntegral_mono' b (fun z u ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r (p z u) 2))
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    using ENNReal.toReal_mono (measure_ne_top (horiz V) K) X
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
