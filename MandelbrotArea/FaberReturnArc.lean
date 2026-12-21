module

public import MandelbrotArea.FaberReturnBound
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
# Uniform angular integrability of the logarithmic kernel on bounded sets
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

@[expose] public def arc := Ioc (0:ℝ) (2*π)
@[expose] public def kernel (s : ℝ) (z : ℂ) (θ : ℝ) := log ‖z-circleMap 0 s θ‖
@[expose] public def clip (s : ℝ) (z : ℂ) := log (max s ‖z‖)

public lemma arc_measure : volume.real arc = 2*π := by
  rw [arc,Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]

public lemma integrable_const (B : ℝ) : IntegrableOn (fun _ ↦ B) arc volume :=
  integrableOn_const (by rw [arc,Real.volume_Ioc];exact ENNReal.ofReal_ne_top)

public lemma arc_average (g : ℂ → ℝ) (r : ℝ) :
    (∫ θ in arc, g (circleMap 0 r θ)) = 2*π*circleAverage g 0 r := by
  rw [Real.circleAverage_def,smul_eq_mul,mul_inv_cancel_left₀ (show 2*π ≠ 0 by positivity),
    intervalIntegral.integral_of_le (by positivity)]
  rfl

public lemma kernel_integrable (s : ℝ) (z : ℂ) : IntegrableOn (kernel s z) arc := by
  have t : AnalyticOnNhd ℂ (fun w : ℂ ↦ z-w) (sphere 0 |s|) :=
    fun _ _ ↦ analyticAt_const.sub analyticAt_id
  have u := t.meromorphicOn.circleIntegrable_log_norm
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at u
  exact u

public lemma kernel_integral (p : 0 < s) (z : ℂ) :
    (∫ θ in arc, kernel s z θ) = 2*π*clip s z := by
  have t := congrArg log (Periods.Distortion.mean_linear (a:=0) p z)
  rw [Periods.Distortion.mean,Real.log_exp,dist_zero_left] at t
  have e : kernel s z = fun θ ↦ log ‖circleMap 0 s θ-z‖ :=
    funext fun θ ↦ by rw [kernel,norm_sub_rev]
  rw [e,arc_average (fun w ↦ log ‖w-z‖),t,clip]

public lemma kernel_norm_bound (p : 0 < s) (e : ‖z‖ ≤ R) :
    (∫ θ in arc, ‖kernel s z θ‖) ≤ 2*π*(2*(R+s)-log s) := by
  have a := kernel_integrable s z
  have b : ∀ θ, kernel s z θ ≤ R+s := by
    intro θ
    apply (Real.log_le_self (_root_.norm_nonneg _)).trans
    exact (norm_sub_le _ _).trans (add_le_add e (by rw [norm_circleMap_zero,abs_of_pos p]))
  have c (θ) : ‖kernel s z θ‖ ≤ 2*(R+s)-kernel s z θ := by
    have y := b θ
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [p,_root_.norm_nonneg z]
  refine (integral_mono a.norm ((integrable_const (2*(R+s))).sub a) c).trans ?_
  change (∫ θ in arc, 2*(R+s)-kernel s z θ) ≤ _
  rw [integral_sub (integrable_const _) a,setIntegral_const,arc_measure,smul_eq_mul,
    kernel_integral p,← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log p (le_max_left _ _)) _)
    (by positivity)
end Return
end
end MandelbrotArea.Faber
