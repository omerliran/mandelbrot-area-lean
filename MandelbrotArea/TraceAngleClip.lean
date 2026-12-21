module

public import MandelbrotArea.TraceAngleFatou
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
# Truncation of a transfer function with no integrability hypothesis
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
namespace Angle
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

@[expose] public def clip (n : ℕ) (x : ℝ) := min (max x (-(n:ℝ))) (n:ℝ)

public lemma lipschitz (n : ℕ) : LipschitzWith 1 (clip n) :=
  (LipschitzWith.max_const (show LipschitzWith 1 (fun x : ℝ ↦ x) from fun x y ↦ by simp) _).min_const _

public theorem clip_diff (n : ℕ) (x y : ℝ) :
    ‖clip n x - clip n y‖ ≤ ‖x-y‖ := by
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using (lipschitz n).dist_le_mul x y

public lemma clip_bound (n : ℕ) (x : ℝ) : ‖clip n x‖ ≤ (n:ℝ) := by
  rw [Real.norm_eq_abs,abs_le,clip]
  exact ⟨le_min (le_max_right ..) (by simp),min_le_right ..⟩

public lemma eventually_clip (x : ℝ) : ∀ᶠ n : ℕ in atTop, clip n x = x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n h
  obtain ⟨a,b⟩ := abs_le.mp h
  exact (congrArg (fun t : ℝ ↦ min t (n:ℝ)) (max_eq_left a)).trans (min_eq_left b)

public theorem bounded_difference (b : Measurable q₁) (n : ℕ) :
    (∫ θ, clip n (q₁ (twice θ)) - clip n (q₁ θ) ∂σ) = 0 := by
  have : IsFiniteMeasure σ := finite_angles
  have d := (lipschitz n).continuous.measurable.comp b
  have Y : Integrable (clip n ∘ q₁) σ :=
    (integrable_const (n:ℝ)).mono' d.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ clip_bound ..)
  have X := (doubling.integrable_comp d.aestronglyMeasurable).mpr Y
  have E := integral_map (μ:=σ) doubling.measurable.aemeasurable d.aestronglyMeasurable
  rw [doubling.map_eq] at E
  change (∫ θ, ((clip n ∘ q₁) ∘ twice) θ - (clip n ∘ q₁) θ ∂σ) = 0
  rw [integral_sub X Y]
  exact sub_eq_zero.mpr E.symm
end Angle
end Tube

end
end MandelbrotArea.Periods.Backward
