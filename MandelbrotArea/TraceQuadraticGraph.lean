module

public import MandelbrotArea.TraceQuadraticRank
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
# The graph formula on the parameter disk, including over the Mandelbrot set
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

public lemma agree (H : System μ V) (u : ‖e‖ ≤ 1) : result V e = V e u := by
  obtain ⟨I,l,_,_,h⟩ := H.joint
  have x : Tendsto (fun n ↦ source n e) I (𝓝 (result V e)) := converge h (.direction e)
  have y : (fun n ↦ source n e) = component u := by
    funext n
    exact FiniteMeasure.toMeasure_injective (source_eq e n)
  rw [y] at x
  exact tendsto_nhds_unique x (h e u)

@[expose] public def normSquare (μ : Space) (V : Family) (e : P) (p : P) :=
  ENNReal.ofReal (‖e.2-e.1*slope μ V p‖^2)

public lemma square_measurable (μ : Space) (V : Family) (e : P) :
    Measurable (normSquare μ V e) :=
  ((measurable_const.sub (measurable_const.mul
    (slope_borel μ V))).norm.pow_const 2).ennreal_ofReal

public theorem graph (H : System μ V) (e : P) :
    (limitMeasure V e).restrict Wide.domain =
      ((vert V).restrict Wide.domain).withDensity (normSquare μ V e) := by
  have o := Wide.domain_open.measurableSet
  have v : vert V = (result V (0,1) : Measure P) := by rw [agree (e:=(0,1)) H unit_fiber]; rfl
  rw [v,← result_eq,← result_density H,← result_density H,restrict_withDensity o,
    restrict_withDensity o,← withDensity_mul _
      (qform_measurable μ V (0,1)).ennreal_ofReal (square_measurable μ V e)]
  refine withDensity_congr_ae ?_
  filter_upwards [rank H,ae_restrict_of_ae (identity_density H e)] with p g a
  rw [a,g,ENNReal.ofReal_mul (qform_nn ..),Pi.mul_apply,normSquare]
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
