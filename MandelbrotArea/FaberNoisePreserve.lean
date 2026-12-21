module

public import MandelbrotArea.FaberNoiseSwap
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
# The average of a Poisson extension on every concentric circle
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

@[expose] public def blend (G : ℂ → ℝ) (w z : ℂ) := poissonKernel 0 w z * G z

public lemma blend_cont (q : s < R) (h : ContinuousOn G (sphere 0 R)) :
    ContinuousOn (uncurry (blend G)) (sphere 0 s ×ˢ sphere 0 R) := by
  have t : ContinuousOn (fun x : ℂ × ℂ ↦ poissonKernel 0 x.1 x.2)
      (sphere 0 s ×ˢ sphere 0 R) := by
    simp only [poissonKernel_def,sub_zero]
    apply ContinuousOn.div ((continuous_snd.norm.pow 2).sub
      (continuous_fst.norm.pow 2)).continuousOn
      ((continuous_snd.sub continuous_fst).norm.pow 2).continuousOn
    exact fun _ y ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (distinct (inside y.1 q) y.2))
  exact t.mul (h.comp continuous_snd.continuousOn fun _ x ↦ x.2)

public lemma smooth_integrable (p : 0 ≤ s) (q : s < R)
    (h : ContinuousOn G (sphere 0 R)) :
    CircleIntegrable (smooth R G) 0 s :=
  panel_slice p (p.trans q.le) (blend_cont q h)

public theorem preserve (p : 0 ≤ s) (q : s < R) (h : ContinuousOn G (sphere 0 R)) :
    circleAverage (smooth R G) 0 s = circleAverage G 0 R := by
  change circleAverage (fun w ↦ circleAverage (blend G w) 0 R) 0 s = _
  rw [swap p (p.trans q.le) (blend_cont q h)]
  apply Real.circleAverage_congr_sphere
  rw [abs_of_nonneg (p.trans q.le)]
  intro z u
  have e : (fun w ↦ blend G w z) = fun w ↦ G z • poissonKernel 0 w z :=
    funext fun w ↦ by rw [blend,smul_eq_mul,mul_comm]
  dsimp only
  rw [e,Real.circleAverage_fun_smul,flipped p u q,smul_eq_mul,mul_one]
end Noise
end
end MandelbrotArea.Faber
