module

public import MandelbrotArea.TraceLandingSpokes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite length almost everywhere toward the boundary
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Shore
open Slice (ann open_ann)
open Distortion (annulus polar_integrable)
open MandelbrotArea.Faber.Harmonic (angles radii near_edge)
variable {θ : ℝ}
open Weak
open Green (expression profile curvature slope_at curvature_at smooth)
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : ℂ → ℂ} {φ ψ : ℂ → ℝ} {e p : ℂ}

open Julia Parapuzzle Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

open MandelbrotArea.Faber (turn)

@[expose] public def approach (c : ℂ) (θ r : ℝ) := external c (circleMap 0 r θ)
@[expose] public def velocity (c : ℂ) (θ r : ℝ) := deriv (external c) (circleMap 0 r θ) * Faber.turn θ

public lemma spoke (p : 0 < r) (q : r < 1) (θ : ℝ) :
    circleMap 0 r θ ∈ ann := by
  rw [ann,mem_ofPred_eq,norm_circleMap_zero,abs_of_pos p]
  exact ⟨p,q⟩

public lemma direction (θ : ℝ) : ‖Faber.turn θ‖ = 1 := by
  rw [Faber.turn,Complex.norm_exp_ofReal_mul_I]

public lemma move (h : c ∈ M) (p : 0 < r) (q : r < 1) (θ : ℝ) :
    HasDerivAt (approach c θ) (velocity c θ r) r := by
  have v : HasDerivAt (fun r : ℝ ↦ circleMap 0 r θ) (Faber.turn θ) r := by
    simpa only [Faber.turn,circleMap_zero,one_mul,Complex.ofReal_one] using
      (hasDerivAt_id' r).ofReal_comp.mul_const (Faber.turn θ)
  exact (slice_analytic h _ (spoke p q θ)).differentiableAt.hasDerivAt.comp r v

public lemma cost (e : r ∈ radii) (θ : ℝ) :
    ‖velocity c θ r‖ ≤ 1 + 2 * (r * energy c (circleMap 0 r θ)) := by
  rw [velocity,norm_mul,direction,mul_one,energy]
  have b : (1:ℝ)/2 < r := e.1
  have h (x : ℝ) : x ≤ 1+2*(r*x^2) := by
    nlinarith [sq_nonneg (x-1/2),mul_nonneg (sub_nonneg.mpr b.le) (sq_nonneg x)]
  exact h _

public lemma velocity_measurable (c : ℂ) (θ : ℝ) : Measurable (velocity c θ) := by
  have u : Continuous (fun r : ℝ ↦ circleMap 0 r θ) := by
    simp only [circleMap_zero]
    exact Complex.continuous_ofReal.mul continuous_const
  exact ((measurable_deriv (external c)).comp u.measurable).mul measurable_const

public theorem length (h : c ∈ M) :
    ∀ᵐ θ ∂volume.restrict angles, IntegrableOn (velocity c θ) (Icc (1/2) 1) := by
  filter_upwards [radial_energy h] with θ e
  have t : IntegrableOn (fun _ ↦ (1:ℝ)) radii volume :=
    integrableOn_const (by rw [radii,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  apply (integrableOn_Icc_iff_integrableOn_Ioo ..).mpr
  refine Integrable.mono' (t.add (e.const_mul 2)) (velocity_measurable c θ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet radii from measurableSet_Ioo)] with r b
  exact cost b _
end Shore
end Tube

end
end MandelbrotArea.Periods.Backward
