module

public import MandelbrotArea.FaberReturnFubini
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

/-!
# A logarithmic truncation estimate valid up to the boundary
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
namespace Return
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open MeromorphicOn

public lemma continuity (p : 0 < r) (q : r < 1) (n : ℕ) :
    Continuous (fun θ ↦ critical n (approach θ r)) :=
  (critical_entire n).continuous.comp
    ((show ContinuousOn param punctured from fun z m ↦
      (param_analytic z m).continuousAt.continuousWithinAt).comp_continuous
      (continuous_circleMap _ _) (spoke p q))

public lemma exterior_cost (p : 1/2 < r) (q : r < 1) (θ : ℝ) :
    ‖approach θ r‖ ≤ 8 := by
  have h : 0 < r := by linarith only [p]
  exact exterior_bound (spoke h q θ) (by rw [norm_circleMap_zero,abs_of_pos h];exact p.le)

public lemma clipped (p : 1/2 < r) (q : r < 1) (n k : ℕ) :
    (∫ θ in arc, clip (target k) (critical n (approach θ r))) ≤
      2*π*(loss k-degree n * log r) := by
  have y : 0 < r := by linarith only [p]
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 8).exists_bound_of_continuousOn
    (critical_entire n).continuous.continuousOn
  refine exchange (positive _) (continuity y q n)
    (fun θ ↦ b _ (mem_closedBall_zero_iff.mpr (exterior_cost p q θ))) (fun φ ↦ ?_)
  let w := circleMap 0 (target k) φ
  have u : ‖w‖ ≤ target k :=
    (norm_circleMap_zero (target k) φ).le.trans_eq (abs_of_pos (positive _))
  change (∫ θ in arc, single n w (circleMap 0 r θ)) ≤ _
  rw [arc_average]
  exact mul_le_mul_of_nonneg_left (single_bound y q u n) (by positivity)

public lemma radial_estimate (p : 1/2 < r) (q : r < 1) (n k : ℕ) :
    (∫ θ in angles, clip (target k) (critical n (approach θ r))) ≤
      2*π*(loss k-degree n * log r) := by
  let g := fun z ↦ clip (target k) (critical n (param z))
  change (∫ θ in angles, g (circleMap 0 r θ)) ≤ _
  rw [angular_integral,← arc_average]
  exact clipped p q n k

public lemma clip_cont (u : 0 < s) : Continuous (clip s) :=
  (continuous_const.max continuous_norm).log
    (fun _ ↦ (u.trans_le (le_max_left _ _)).ne')
end Return
end
end MandelbrotArea.Faber
