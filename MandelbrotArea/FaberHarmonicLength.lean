module

public import MandelbrotArea.FaberHarmonicSpokes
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
# Almost every radial path has integrable derivative up to the landing point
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

@[expose] public def approach (θ r : ℝ) := param (circleMap 0 r θ)
@[expose] public def velocity (θ r : ℝ) := deriv param (circleMap 0 r θ) * turn θ

public lemma spoke (p : 0 < r) (q : r < 1) (θ : ℝ) :
    circleMap 0 r θ ∈ punctured :=
  on_sphere p q (circleMap_mem_sphere _ p.le _)

public lemma direction (θ : ℝ) : ‖turn θ‖ = 1 := by
  rw [turn,Complex.norm_exp_ofReal_mul_I]

public lemma move (p : 0 < r) (q : r < 1) (θ : ℝ) :
    HasDerivAt (approach θ) (velocity θ r) r := by
  have v : HasDerivAt (fun r : ℝ ↦ circleMap 0 r θ) (turn θ) r := by
    simpa only [turn,circleMap_zero,one_mul,Complex.ofReal_one] using
      (hasDerivAt_id' r).ofReal_comp.mul_const (turn θ)
  exact (param_analytic _ (spoke p q θ)).differentiableAt.hasDerivAt.comp r v

public lemma cost (e : r ∈ radii) (θ : ℝ) :
    ‖velocity θ r‖ ≤ 1 + 2 * (r * speed (circleMap 0 r θ)) := by
  rw [velocity,norm_mul,direction,mul_one,speed]
  have b : (1:ℝ)/2 < r := e.1
  have h (x : ℝ) : x ≤ 1+2*(r*x^2) := by
    nlinarith [sq_nonneg (x-1/2),mul_nonneg (sub_nonneg.mpr b.le) (sq_nonneg x)]
  exact h _

public lemma velocity_measurable (θ : ℝ) : Measurable (velocity θ) := by
  have u : Continuous (fun r : ℝ ↦ circleMap 0 r θ) := by
    simp only [circleMap_zero]
    exact Complex.continuous_ofReal.mul continuous_const
  exact ((measurable_deriv param).comp u.measurable).mul measurable_const

public theorem length :
    ∀ᵐ θ ∂volume.restrict angles, IntegrableOn (velocity θ) (Icc (1/2) 1) := by
  filter_upwards [radial_energy] with θ e
  have t : IntegrableOn (fun _ ↦ (1:ℝ)) radii volume :=
    integrableOn_const (by rw [radii,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  apply (integrableOn_Icc_iff_integrableOn_Ioo ..).mpr
  refine Integrable.mono' (t.add (e.const_mul 2)) (velocity_measurable θ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet radii from measurableSet_Ioo)] with r b
  exact cost b _
end Harmonic
end
end MandelbrotArea.Faber
