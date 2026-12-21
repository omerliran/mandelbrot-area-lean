module

public import MandelbrotArea.FaberNoiseLinear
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
# Mean squared oscillation as a difference of two Parseval means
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

@[expose] public def moment (f : ℂ → ℂ) (R : ℝ) := circleAverage (fun z ↦ ‖f z‖^2) 0 R
@[expose] public def variance (f : ℂ → ℂ) (R : ℝ) (w : ℂ) :=
  smooth R (fun z ↦ ‖f z-f w‖^2) w

public lemma fluctuation (h : AnalyticOnNhd ℂ f (closedBall 0 R)) (u : w ∈ ball 0 R) :
    variance f R w = smooth R (fun z ↦ ‖f z‖^2) w - ‖f w‖^2 := by
  let L (z : ℂ) := (f z*conj (f w)).re
  have e : HarmonicOnNhd L (closedBall 0 R) :=
    fun z m ↦ ((h z m).mul analyticAt_const).harmonicAt_re
  have g := h.continuousOn.mono sphere_subset_closedBall
  have c : ContinuousOn L (sphere 0 R) :=
    Complex.continuous_re.comp_continuousOn (g.mul continuousOn_const)
  have d : (fun z ↦ ‖f z-f w‖^2) =
      fun z ↦ (‖f z‖^2+‖f w‖^2) - 2*L z := by
    funext z
    simp only [L,← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  have y : L w = ‖f w‖^2 := by
    dsimp only [L]
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [variance,d,smooth_sub (G:=fun z ↦ ‖f z‖^2+‖f w‖^2) (H:=fun z ↦ 2*L z) u
    ((g.norm.pow 2).add continuousOn_const) (continuousOn_const.mul c),
    smooth_add (G:=fun z ↦ ‖f z‖^2) u (g.norm.pow 2) continuousOn_const,smooth_const u,smooth_mul,
    reproduce u e,y]
  ring

public theorem integrated (h : AnalyticOnNhd ℂ f (closedBall 0 R)) (p : 0 ≤ s)
    (q : s < R) :
    CircleIntegrable (variance f R) 0 s ∧
    circleAverage (variance f R) 0 s = moment f R - moment f s := by
  let G := fun z ↦ ‖f z‖^2
  have a : ContinuousOn G (sphere 0 R) := (h.continuousOn.norm.pow 2).mono sphere_subset_closedBall
  have b : CircleIntegrable G 0 s := ContinuousOn.circleIntegrable p
    ((h.continuousOn.norm.pow 2).mono (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall q.le)))
  have e : EqOn (variance f R) (fun w ↦ smooth R G w - G w) (sphere 0 |s|) := by
    rw [abs_of_nonneg p]
    exact fun _ m ↦ fluctuation h (inside m q)
  have t := smooth_integrable p q a
  constructor
  · rw [circleIntegrable_def]
    have g : CircleIntegrable (fun w ↦ smooth R G w - G w) 0 s := t.sub b
    rw [circleIntegrable_def] at g
    have j : (fun θ ↦ variance f R (circleMap 0 s θ)) =
        fun θ ↦ smooth R G (circleMap 0 s θ) - G (circleMap 0 s θ) :=
      funext fun θ ↦ e ((abs_of_nonneg p).symm ▸ circleMap_mem_sphere 0 p θ)
    rwa [j]
  rw [Real.circleAverage_congr_sphere e,Real.circleAverage_fun_sub t b,preserve p q a]
  rfl
end Noise
end
end MandelbrotArea.Faber
