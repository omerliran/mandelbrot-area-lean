module

public import MandelbrotArea.FaberNoiseVariance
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

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Poisson

/-!
# Joint continuity and boundary limits of radial moments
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
namespace Noise
open Return
open InnerProductSpace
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

@[expose] public def domain := Icc (1/2:ℝ) 1 ×ˢ Return.safe

public lemma domain_compact : IsCompact domain := isCompact_Icc.prod Return.compact

public lemma domain_inside (p : 1/2 < r) (q : r < 1) (θ : ℝ) :
    (r, Harmonic.approach θ r) ∈ domain := ⟨⟨p.le,q.le⟩,safe_approach p q θ⟩

public lemma domain_limit :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (fun r ↦ (r,Harmonic.approach θ r))
      (𝓝[<] 1) (𝓝[domain] (1,land θ)) := by
  filter_upwards [landing] with θ h
  have t : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨t.prodMk_nhds h,
    near_edge.mono fun _ e ↦ domain_inside e.1 e.2 θ⟩

public theorem pass {F : ℝ × ℂ → ℝ} (h : ContinuousOn F domain) :
    Tendsto (fun r ↦ ∫ θ in angles, F (r,Harmonic.approach θ r)) (𝓝[<] 1)
      (𝓝 (∫ θ in angles, F (1,land θ))) := by
  obtain ⟨B,b⟩ := domain_compact.exists_bound_of_continuousOn h
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun r θ ↦ F (r,Harmonic.approach θ r)) (fun _ ↦ B) ?_
    (near_edge.mono fun _ e ↦ Eventually.of_forall fun _ ↦ b _ (domain_inside e.1 e.2 _))
    (integrableOn_const (by rw [angles,Real.volume_Ioo];exact ENNReal.ofReal_ne_top)) ?_
  · filter_upwards [near_edge] with r e
    have t : Continuous (fun θ ↦ Harmonic.approach θ r) :=
      continuity (by linarith only [e.1]) e.2 0
    exact (h.comp_continuous (continuous_const.prodMk t)
      (domain_inside e.1 e.2)).aestronglyMeasurable
  filter_upwards [domain_limit,safe_land] with θ t u
  exact (h (1,land θ) ⟨⟨by norm_num,le_rfl⟩,u⟩).tendsto.comp t

public theorem pass_circle {F : ℝ × ℂ → ℝ} (h : ContinuousOn F domain)
    (e : ∀ z ∈ punctured, G z = F (‖z‖,param z)) :
    Tendsto (fun r ↦ 2*π*circleAverage G 0 r) (𝓝[<] 1)
      (𝓝 (∫ θ in angles, F (1,land θ))) := by
  refine (pass h).congr' (Dynamical.radii.mono fun r b ↦ ?_)
  dsimp only
  rw [← angular_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun θ ↦ by
    dsimp only
    rw [e _ (spoke b.1 b.2 θ),norm_circleMap_zero,abs_of_pos b.1]
    rfl
end Noise
end
end MandelbrotArea.Faber
