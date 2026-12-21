module

public import MandelbrotArea.FaberReturnClipped
public import MandelbrotArea.ContactCoverage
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
# Boundary convergence for observables continuous off the attracting locus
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

@[expose] public def safe := closedBall (0:ℂ) 8 \ attracting

public lemma compact : IsCompact safe :=
  (isCompact_closedBall ..).diff attracting_open

public lemma safe_exterior (u : z ∈ punctured) : param z ∉ attracting :=
  fun h ↦ exterior u.2 (mem_ball_zero_iff.mp u.1) (all_subset h)

public lemma safe_approach (p : 1/2 < r) (q : r < 1) (θ : ℝ) :
    approach θ r ∈ safe :=
  ⟨mem_closedBall_zero_iff.mpr (exterior_cost p q θ),
    safe_exterior (spoke (by linarith only [p]) q θ)⟩

public lemma safe_land : ∀ᵐ θ ∂volume.restrict angles, land θ ∈ safe :=
  landing.mono fun θ h ↦ compact.isClosed.mem_of_tendsto h
    (near_edge.mono fun _ e ↦ safe_approach e.1 e.2 θ)

public lemma safe_critical (h : c ∈ safe) (n : ℕ) : critical n c ≠ 0 :=
  Visits.LocalSize.no_zero h.2 _

public lemma along_continuous (h : ContinuousOn G safe) (p : 1/2 < r) (q : r < 1) :
    Continuous (fun θ ↦ G (approach θ r)) :=
  h.comp_continuous (show Continuous (fun θ ↦ approach θ r) from
    continuity (by linarith only [p]) q 0) (safe_approach p q)

public lemma along_limit (h : ContinuousOn G safe) :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (fun r ↦ G (approach θ r))
        (𝓝[<] 1) (𝓝 (G (land θ))) := by
  filter_upwards [landing,safe_land] with θ u t
  exact (h _ t).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨u,near_edge.mono fun _ e ↦ safe_approach e.1 e.2 θ⟩)

public lemma along_integrable (h : ContinuousOn G safe) :
    IntegrableOn (fun θ ↦ G (land θ)) angles := by
  obtain ⟨B,b⟩ := compact.exists_bound_of_continuousOn h
  have g : IntegrableOn (fun _ ↦ B) angles volume :=
    integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
  refine Integrable.mono' g ?_ (safe_land.mono fun _ t ↦ b _ t)
  let F (r : ℝ) (θ : ℝ) := if 1/2 < r ∧ r < 1 then G (approach θ r) else 0
  have a (r : ℝ) : Continuous (F r) := by
    by_cases e : 1/2 < r ∧ r < 1
    · simp only [F,ite_eq_left e]
      exact along_continuous h e.1 e.2
    simp only [F,ite_eq_right e]
    exact continuous_const
  refine aestronglyMeasurable_of_tendsto_ae (f:=F) (𝓝[<] (1:ℝ))
    (fun r ↦ (a r).aestronglyMeasurable) ?_
  exact (along_limit h).mono fun _ t ↦ t.congr' (near_edge.mono
    fun _ e ↦ by simp only [F,ite_eq_left e])

public theorem boundary_limit (h : ContinuousOn G safe) :
    Tendsto (fun r ↦ ∫ θ in angles, G (approach θ r)) (𝓝[<] 1)
      (𝓝 (∫ θ in angles, G (land θ))) := by
  obtain ⟨B,b⟩ := compact.exists_bound_of_continuousOn h
  refine tendsto_integral_filter_of_dominated_convergence (F:=fun r θ ↦ G (approach θ r))
    (fun _ ↦ B) (near_edge.mono fun _ e ↦ (along_continuous h e.1 e.2).aestronglyMeasurable)
    (near_edge.mono fun _ e ↦ Eventually.of_forall fun _ ↦ b _ (safe_approach e.1 e.2 _))
    ?_ (along_limit h)
  exact integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)
end Return
end
end MandelbrotArea.Faber
