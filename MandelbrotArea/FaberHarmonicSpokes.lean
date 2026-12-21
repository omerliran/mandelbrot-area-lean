module

public import MandelbrotArea.FaberDynamicalLimit
public import MandelbrotArea.DistortionPolar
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

/-!
# Finite radial energy for almost every parameter angle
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
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

@[expose] public def radii := Ioo (1/2:ℝ) 1
@[expose] public def angles := Ioo (-π) π
@[expose] public def speed (z : ℂ) := ‖deriv param z‖^2

public lemma radius_pos : radii ⊆ Ioi (0:ℝ) :=
  fun _ h ↦ lt_trans (by norm_num) h.1

public lemma sub : annulus radii ⊆ punctured :=
  fun _ h ↦ ⟨mem_ball_zero_iff.mpr h.2,norm_pos_iff.mp (radius_pos h)⟩

public lemma speed_measurable : Measurable speed := (measurable_deriv param).norm.pow_const _

public theorem finite : IntegrableOn speed (annulus radii) := by
  have m : MeasurableSet (annulus radii) := measurable_norm measurableSet_Ioo
  have a : param '' annulus radii ⊆ closedBall 0 8 := by
    rintro _ ⟨z,h,rfl⟩
    exact mem_closedBall_zero_iff.mpr (exterior_bound (sub h) h.1.le)
  have y : ∀ z ∈ annulus radii, HasFDerivWithinAt param (fderiv ℝ param z) (annulus radii) z :=
    fun z h ↦ ((param_analytic z (sub h)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have t := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m y
    (param_inj.mono sub) (fun _ ↦ (1:ℝ))).mp (integrableOn_const
      ((measure_mono a).trans_lt measure_closedBall_lt_top).ne)
  refine t.congr_fun (fun z h ↦ ?_) m
  dsimp only
  rw [Complex.fderiv_det (param_analytic z (sub h)).differentiableAt,abs_sq,
    smul_eq_mul,mul_one,speed]

public theorem radial_energy :
    ∀ᵐ θ ∂volume.restrict angles,
      IntegrableOn (fun r ↦ r * speed (circleMap 0 r θ)) radii := by
  have e := (polar_integrable measurableSet_Ioo radius_pos speed_measurable
    (fun _ ↦ sq_nonneg _)).mpr finite
  change Integrable _ ((volume.prod volume).restrict _) at e
  rw [← Measure.prod_restrict] at e
  exact e.prod_left_ae
end Harmonic
end
end MandelbrotArea.Faber
