module

public import MandelbrotArea.FaberHarmonicTrace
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
# Passing each squared coefficient to the angular boundary integral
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

variable {θ : ℝ}

public lemma angular_integral (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in angles, f (circleMap 0 r θ)) = 2*π*circleAverage f 0 r := by
  rw [Real.circleAverage_eq_integral_add (-π),smul_eq_mul,
    mul_inv_cancel_left₀ (show 2*π ≠ 0 by positivity),
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 r θ)),
    zero_add,show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),angles,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

public lemma one_integrable : IntegrableOn (fun _ ↦ (1:ℝ)) angles volume :=
  integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)

public lemma trace_integrable (m : ℕ) : IntegrableOn (trace m) angles := by
  refine Integrable.mono' one_integrable (trace_measurable m) ?_
  filter_upwards [membership] with θ e
  rw [Real.norm_of_nonneg (trace_nonneg _ _)]
  exact trace_le e _

public lemma sum_integrable : IntegrableOn traceSum angles := by
  refine Integrable.mono' one_integrable (AEStronglyMeasurable.tsum trace_measurable) ?_
  filter_upwards [membership] with θ e
  change ‖traceSum θ‖ ≤ 1
  rw [Real.norm_of_nonneg (trace_bounds e).2.1]
  exact (trace_bounds e).2.2

public lemma angular_limit (m : ℕ) :
    Tendsto (fun r ↦ ∫ θ in angles, term m (circleMap 0 r θ))
      (𝓝[<] 1) (𝓝 (∫ θ in angles, trace m θ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun r θ ↦ term m (circleMap 0 r θ)) (fun _ ↦ 1)
    (Dynamical.radii.mono fun r e ↦ (angular_continuous e.1 e.2 m).aestronglyMeasurable)
    ?_ one_integrable (trace_limit m)
  filter_upwards [Dynamical.radii] with r h
  exact Eventually.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (term_pos _ _)]
    exact term_le (spoke h.1 h.2 θ) _
end Harmonic
end
end MandelbrotArea.Faber
