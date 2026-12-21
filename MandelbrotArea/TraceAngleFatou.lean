module

public import MandelbrotArea.TraceAngleValues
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

public import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A lower bound on the logarithmic mean of the landing points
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
namespace Angle
open Slice (ann open_ann)
open Shore (land approach landing spoke measurable_fiber)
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

open Slice (rate rate_nonneg rate_cont tight)
variable {q₁ : ℝ → ℝ} {C D ε : ℝ}

variable {Z W U₁ U₂ : ℝ → ℂ}


open InnerProductSpace
open Faber.Dynamical (numerator height)
open Real (log)

public lemma finite_angles : IsFiniteMeasure σ := by
  unfold σ angles
  infer_instance

public theorem lower (h : c ∈ M) (w : ∀ᵐ θ ∂σ, Shore.land c θ ≠ 0) :
    Integrable (edge c) σ ∧ 0 ≤ ∫ θ, edge c θ ∂σ := by
  have : IsFiniteMeasure σ := finite_angles
  let a (n : ℕ) := phase c (Shore.level (n+1))
  let B := log 4
  have b : 0 ≤ B := Real.log_nonneg (by norm_num)
  have C : Integrable (fun _ ↦ B) σ := integrable_const _
  have d (n : ℕ) : Measurable (a n) :=
    (regular h (Shore.positive (sample n)) (sample n).2).measurable
  have A : ∀ᵐ θ ∂σ, edge c θ ≤ B :=
    (edge_limit h w).mono fun θ v ↦ le_of_tendsto v
      (Eventually.of_forall fun n ↦ phase_norm h (sample n) _)
  have D : 0 ≤ᵐ[σ] (fun θ ↦ B - edge c θ) := A.mono fun _ v ↦ sub_nonneg.mpr v
  have N (n : ℕ) :
      (∫⁻ θ, ENNReal.ofReal (B - a n θ) ∂σ) =
        ENNReal.ofReal (∫ _ : ℝ, B ∂σ) := by
    have E := finite h (sample n)
    rw [← ofReal_integral_eq_lintegral_ofReal (f:=fun θ ↦ B - a n θ) (C.sub E) (Eventually.of_forall
      fun θ ↦ sub_nonneg.mpr (phase_norm h (sample n) θ))]
    dsimp only [a]
    rw [integral_sub C E,mean_zero h (Shore.positive (sample n)) (sample n).2,sub_zero]
  have J : (∫⁻ θ, ENNReal.ofReal (B-edge c θ) ∂σ) ≤ ENNReal.ofReal (∫ _ : ℝ, B ∂σ) := by
    have L := lintegral_liminf_le (μ:=σ) (u:=atTop)
      (f:=fun n θ ↦ ENNReal.ofReal (B - a n θ))
      (fun n ↦ (measurable_const.sub (d n)).ennreal_ofReal)
    simp_rw [N,liminf_const] at L
    refine le_trans (lintegral_mono_ae ?_) L
    filter_upwards [edge_limit h w] with θ v
    exact (ENNReal.tendsto_ofReal (v.const_sub B)).liminf_eq.symm.le
  have H : Integrable (fun θ ↦ B - edge c θ) σ :=
    ⟨(measurable_const.sub (edge_measurable c)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal D).mpr (J.trans_lt ENNReal.ofReal_lt_top)⟩
  have W : Integrable (edge c) σ := by
    have Y : Integrable (fun θ ↦ B - (B - edge c θ)) σ := C.sub H
    simpa only [sub_sub_cancel] using Y
  have Z := ENNReal.toReal_mono ENNReal.ofReal_ne_top J
  rw [← ofReal_integral_eq_lintegral_ofReal H D,ENNReal.toReal_ofReal (integral_nonneg_of_ae D),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ b),integral_sub C W] at Z
  exact ⟨W,by linarith⟩
end Angle
end Tube

end
end MandelbrotArea.Periods.Backward
