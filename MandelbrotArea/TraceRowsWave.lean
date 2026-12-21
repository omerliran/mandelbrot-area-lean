module

public import MandelbrotArea.TraceRowsValue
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

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Convergence and continuity on interior circles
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
namespace Rows
open Slice (ann open_ann)
open Shore (land approach landing spoke measurable_fiber)
open Distortion (annulus polar_integrable)
open MandelbrotArea.Faber.Harmonic (angles radii near_edge)
variable {θ : ℝ}
open Weak
open Green (expression profile curvature slope_at curvature_at smooth)
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : ℂ → ℂ} {φ ψ : ℂ → ℝ} {e p : ℂ}

open Julia Parapuzzle Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

open MandelbrotArea.Faber (turn)

open Slice (rate rate_nonneg rate_cont tight)
variable {q₁ : ℝ → ℝ} {C D ε : ℝ}

variable {Z W U₁ U₂ : ℝ → ℂ}


open InnerProductSpace
open Faber.Dynamical (numerator height)
open Real (log)

variable {μ μ' : Weak.Space} {V V' : Directional.Family} {Y : ℂ × ℝ → ℂ}

open Faber Faber.Dynamical Faber.Profile
open Finset (range)
open Angle (σ)
open scoped ComplexConjugate
variable {B D : ℕ → ℂ}

open Periods.RadialSum.TracePair.Rotation (cross)
open Real (circleAverage)
open scoped InnerProductSpace

@[expose] public def wave (c : ℂ) (r : ℝ) (z : ℂ) := value c (r*z)
@[expose] public def signal (c : ℂ) (r θ : ℝ) := value c (circleMap 0 r θ)

public lemma wave_argument (a : 0 ≤ r) (e : ‖z‖ = 1) : ‖(r:ℂ)*z‖ = r := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a,e,mul_one]

public lemma wave_series (h : Good c) (a : 0 ≤ r) (b : r < 1) (z : ℂ) (e : ‖z‖ = 1) :
    HasSum (fun j ↦ (row c (j+1)*(r:ℂ)^j)*z^j) (wave c r z) := by
  refine (sum_value h ((wave_argument a e).trans_lt b)).congr_fun fun i ↦ ?_
  rw [mul_pow,mul_assoc]

public lemma wave_continuous (h : Good c) (a : 0 ≤ r) (b : r < 1) :
    ContinuousOn (wave c r) (sphere 0 1) := by
  unfold wave value
  refine continuousOn_tsum (fun i ↦ by fun_prop)
    ((summable_geometric_of_lt_one a b).mul_left (Profile.response c+1)) ?_
  intro i z e
  rw [norm_mul,norm_pow,wave_argument a (mem_sphere_zero_iff_norm.mp e)]
  exact mul_le_mul_of_nonneg_right (bound h _) (by positivity)

public lemma signal_wave (c : ℂ) (r θ : ℝ) : signal c r θ = wave c r (circleMap 0 1 θ) := by
  simp only [signal,wave,circleMap_zero,Complex.ofReal_one,one_mul]

public theorem continuous (h : Good c) (a : 0 ≤ r) (b : r < 1) :
    Continuous (signal c r) := by
  rw [show signal c r = wave c r ∘ circleMap 0 1 from funext (signal_wave c r)]
  apply (wave_continuous h a b).comp_continuous (continuous_circleMap _ _)
  intro θ
  simp [norm_circleMap_zero]
end Rows
end Tube

end
end MandelbrotArea.Periods.Backward
