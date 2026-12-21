module

public import MandelbrotArea.FaberHarmonicBoundary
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
# Boundary values of each dynamical coefficient on almost every ray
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

@[expose] public def trace (m : ℕ) (θ : ℝ) :=
  (2*(m:ℝ)+1)*‖polynomial (m+1) (land θ)‖^2

@[expose] public def filled (θ : ℝ) := volume.real (Julia.body (land θ))/π
@[expose] public def traceSum (θ : ℝ) := ∑' m, trace m θ

public lemma trace_nonneg (m : ℕ) (θ : ℝ) : 0 ≤ trace m θ := by
  unfold trace
  positivity

public lemma trace_series (e : land θ ∈ M) :
    HasSum (fun m ↦ trace m θ) (1-filled θ) := julia_series e

public lemma trace_bounds (e : land θ ∈ M) :
    traceSum θ = 1-filled θ ∧ 0 ≤ traceSum θ ∧ traceSum θ ≤ 1 := by
  have h : traceSum θ = 1-filled θ := (trace_series e).tsum_eq
  rw [h]
  exact ⟨rfl,HasSum.nonneg (fun _ ↦ trace_nonneg _ _) (trace_series e),
    sub_le_self _ (div_nonneg measureReal_nonneg Real.pi_pos.le)⟩

public lemma trace_le (e : land θ ∈ M) (m : ℕ) : trace m θ ≤ 1 :=
  ((trace_series e).summable.le_tsum m (fun _ _ ↦ trace_nonneg _ _)).trans
    (trace_bounds e).2.2

public lemma term_le (u : z ∈ punctured) (m : ℕ) : term m z ≤ 1 := by
  have t := (exterior_series u).summable.le_tsum m (fun _ _ ↦ term_pos _ _)
  rw [(exterior_series u).tsum_eq] at t
  exact t.trans (sub_le_self _ (bounds u).1)

public theorem trace_limit (m : ℕ) :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (fun r ↦ term m (circleMap 0 r θ))
      (𝓝[<] 1) (𝓝 (trace m θ)) := by
  filter_upwards [landing] with θ h
  have t : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have v := (((polynomial_analytic (m+1) (land θ)).continuousAt.tendsto).comp h).norm
  have b := (((t.pow (m+1)).mul v).pow 2).const_mul (2*(m:ℝ)+1)
  rw [one_pow,one_mul] at b
  refine b.congr' (Dynamical.radii.mono fun r e ↦ ?_)
  dsimp only [Function.comp_apply,approach]
  rw [Dynamical.term,(expansion _).relates _ (spoke e.1 e.2 θ),norm_mul,norm_pow,
    norm_circleMap_zero,abs_of_pos e.1]

public lemma trace_measurable (m : ℕ) :
    AEStronglyMeasurable (trace m) (volume.restrict angles) := by
  let F (r : ℝ) (θ : ℝ) := if 0 < r ∧ r < 1 then term m (circleMap 0 r θ) else 0
  have a (r : ℝ) : Continuous (F r) := by
    by_cases e : 0 < r ∧ r < 1
    · simp only [F,ite_eq_left e]
      exact angular_continuous e.1 e.2 m
    simp only [F,ite_eq_right e]
    exact continuous_const
  refine aestronglyMeasurable_of_tendsto_ae (f:=F) (𝓝[<] (1:ℝ))
    (fun r ↦ (a r).aestronglyMeasurable) ?_
  exact (trace_limit m).mono fun θ h ↦ h.congr' (Dynamical.radii.mono
    fun _ e ↦ by simp only [F,ite_eq_left e])
end Harmonic
end
end MandelbrotArea.Faber
