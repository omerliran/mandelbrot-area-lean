module

public import MandelbrotArea.TraceSliceMass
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
# Finite radial energy in every connected dynamical plane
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

@[expose] public def energy (c z : ℂ) := ‖deriv (external c) z‖^2

public lemma positive : radii ⊆ Ioi (0:ℝ) :=
  fun _ h ↦ lt_trans (by norm_num) h.1

public lemma sub : annulus radii ⊆ ann :=
  fun _ h ↦ ⟨positive h,h.2⟩

public lemma bounded (h : c ∈ M) (l : z ∈ annulus radii) :
    ‖external c z‖ ≤ max 4 ‖c‖ := by
  by_contra! H
  have K := (Weak.normalized (max_lt_iff.mp H).1.le (max_lt_iff.mp H).2.le).2
  rw [slice_value h (positive l) l.2] at K
  have A : 1/2 < ‖z‖ := l.1
  nlinarith [(max_lt_iff.mp H).1]

public lemma energy_measurable (c : ℂ) : Measurable (energy c) :=
  (measurable_deriv (external c)).norm.pow_const _

public theorem finite (h : c ∈ M) : IntegrableOn (energy c) (annulus radii) := by
  have m : MeasurableSet (annulus radii) := measurable_norm measurableSet_Ioo
  have a : external c '' annulus radii ⊆ closedBall 0 (max 4 ‖c‖) := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_closedBall_zero_iff.mpr (bounded h hz)
  have y : ∀ z ∈ annulus radii,
      HasFDerivWithinAt (external c) (fderiv ℝ (external c) z) (annulus radii) z :=
    fun z x ↦ ((slice_analytic h z (sub x)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have t := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m y
    ((slice_inj h).mono sub) (fun _ ↦ (1:ℝ))).mp (integrableOn_const
      ((measure_mono a).trans_lt measure_closedBall_lt_top).ne)
  refine t.congr_fun (fun z x ↦ ?_) m
  dsimp only
  rw [Complex.fderiv_det (slice_analytic h z (sub x)).differentiableAt,abs_sq,
    smul_eq_mul,mul_one,energy]

public theorem radial_energy (h : c ∈ M) :
    ∀ᵐ θ ∂volume.restrict angles,
      IntegrableOn (fun r ↦ r * energy c (circleMap 0 r θ)) radii := by
  have e := (polar_integrable measurableSet_Ioo positive (energy_measurable c)
    (fun _ ↦ sq_nonneg _)).mpr (finite h)
  change Integrable _ ((volume.prod volume).restrict _) at e
  rw [← Measure.prod_restrict] at e
  exact e.prod_left_ae
end Shore
end Tube

end
end MandelbrotArea.Periods.Backward
