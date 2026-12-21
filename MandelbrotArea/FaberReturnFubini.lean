module

public import MandelbrotArea.FaberReturnArc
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
# Changing the order of the two circles for logarithmic potentials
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

@[expose] public def μ := volume.restrict arc

public instance finite_measure : IsFiniteMeasure μ := by
  constructor
  rw [μ,Measure.restrict_apply_univ,arc,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

@[expose] public def joint (s : ℝ) (F : ℝ → ℂ) (θ φ : ℝ) := kernel s (F θ) φ

public lemma joint_integrable {F : ℝ → ℂ} (p : 0 < s)
    (e : Continuous F) (b : ∀ θ, ‖F θ‖ ≤ R) :
    Integrable (uncurry (joint s F)) (μ.prod μ) := by
  have u : Measurable (uncurry (joint s F)) :=
    ((e.measurable.comp measurable_fst).sub
      ((continuous_circleMap 0 s).measurable.comp measurable_snd)).norm.log
  rw [integrable_prod_iff u.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun θ ↦ kernel_integrable s (F θ),?_⟩
  refine Integrable.mono' (integrable_const (2*π*(2*(R+s)-log s)))
    (u.stronglyMeasurable.norm.integral_prod_right' (ν:=μ)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ _root_.norm_nonneg _))]
    exact kernel_norm_bound p (b θ)

public lemma exchange {F : ℝ → ℂ} (p : 0 < s)
    (e : Continuous F) (b : ∀ θ, ‖F θ‖ ≤ R)
    (h : ∀ φ, (∫ θ in arc, kernel s (F θ) φ) ≤ 2*π*r) :
    (∫ θ in arc, clip s (F θ)) ≤ 2*π*r := by
  have a := joint_integrable p e b
  have t := integral_integral_swap a
  have d := integral_mono a.integral_prod_right (integrable_const (2*π*r)) h
  change (∫ φ, ∫ θ, joint s F θ φ ∂μ ∂μ) ≤ ∫ _ in arc, 2*π*r at d
  rw [← t,setIntegral_const,arc_measure,smul_eq_mul] at d
  change (∫ θ in arc, ∫ φ in arc, kernel s (F θ) φ) ≤ _ at d
  simp_rw [kernel_integral p] at d
  rw [integral_const_mul] at d
  exact le_of_mul_le_mul_left d (by positivity)
end Return
end
end MandelbrotArea.Faber
