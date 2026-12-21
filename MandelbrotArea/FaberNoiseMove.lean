module

public import MandelbrotArea.FaberNoisePoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# Moving the earlier factor through the Poisson integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Noise
open Return
open InnerProductSpace
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Access
open Periods.Renorm.Julia (value_iter)
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

open Periods (attracting attracting_open all_subset)
variable {G H : ℂ → ℝ}

public lemma moving (b : R < 1) (e : w ∈ ball 0 R) (k i j : ℕ) :
    smooth R (pair k i j) w ≤
    shortLog k i w * phase j w + span k * smooth R (error k j) w +
      (span k * Return.target k + toll k * variance (wave i) R w) := by
  let A := fun z ↦ shortLog k i w * phase j z
  let B := fun z ↦ span k * error k j z
  let C := fun _ : ℂ ↦ span k * Return.target k
  let D := fun z ↦ toll k * ‖wave i z-wave i w‖^2
  have a : ContinuousOn A (sphere 0 R) := continuousOn_const.mul (phase_cont j b)
  have t : ContinuousOn B (sphere 0 R) := continuousOn_const.mul (error_cont k j b)
  have c : ContinuousOn C (sphere 0 R) := continuousOn_const
  have d : ContinuousOn D (sphere 0 R) :=
    continuousOn_const.mul (((wave_cont i b).sub continuousOn_const).norm.pow 2)
  have x : ContinuousOn (fun z ↦ A z + B z) (sphere 0 R) := a.add t
  have y : ContinuousOn (fun z ↦ C z + D z) (sphere 0 R) := c.add d
  refine (smooth_mono e (pair_cont k i j b)
    (H:=fun z ↦ (A z+B z)+(C z+D z)) (x.add y) (fun z _ ↦ product k i j z w)).trans_eq ?_
  rw [smooth_add e x y,smooth_add e a t,smooth_add e c d]
  dsimp only [A,B,C,D]
  rw [smooth_mul,smooth_mul,smooth_const e,smooth_mul,reproduce e (harmonic b j)]
  rfl

public lemma point_le (h : 3 ≤ k) (p : 3/4 < R) (q : R < 1) (u : i+10*k ≤ j)
    (v : w ∈ sphere 0 (radius i k R)) :
    smooth R (pair k i j) w ≤
      9 * span k * Return.target k + span k * smooth R (error k j) w +
        toll k * variance (wave i) R w := by
  have a := le_abs_self (shortLog k i w * phase j w)
  rw [abs_mul] at a
  have t := a.trans (mul_le_mul (short_bound ..) (later h p q u v)
    (abs_nonneg _) (span_pos k).le)
  refine (moving q (inside v (separate h p i).2) k i j).trans ?_
  linarith only [t]
end Noise
end
end MandelbrotArea.Faber
