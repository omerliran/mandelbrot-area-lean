module

public import MandelbrotArea.FaberNoiseScale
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
# Simultaneous estimates for two well separated critical iterates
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

public lemma later (h : 3 ≤ k) (p : 3/4 < R) (q : R < 1) (u : i+10*k ≤ j)
    (v : z ∈ sphere 0 (radius i k R)) :
    |phase j z| ≤ 8 * Return.target k := by
  obtain ⟨g,t⟩ := separate h p i
  have e := mem_sphere_zero_iff_norm.mp v
  have b : ‖z‖ ≤ 1 - gap i k := by
    rw [e,radius]
    exact mul_le_of_le_one_left (by linarith [gap_le i h]) q.le
  have a := power_estimate (_root_.norm_nonneg _) b (gap_pos _ _) (degree_prod u)
    (positive _).le
  refine (attenuation (on_sphere (by linarith only [g]) (t.trans q) v)
    (g.trans_eq e.symm) (a.trans (tiny h))).trans ?_
  exact mul_le_mul_of_nonneg_left a (by norm_num)

public lemma earlier (h : 3 ≤ k) (p : 3/4 < R) (q : R < 1) (i : ℕ) :
    circleAverage (variance (wave i) R) 0 (radius i k R) ≤ 8 * (Return.target k)^4 := by
  obtain ⟨g,t⟩ := separate h p i
  refine (noise i (by linarith only [g]) t q).trans ?_
  have e : 8*(R-radius i k R)*degree i = 8 * (R * ((Return.target k)^4)) := by
    have a := degree_pos i
    rw [radius,gap]
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) q.le)
    (by norm_num)
end Noise
end
end MandelbrotArea.Faber
