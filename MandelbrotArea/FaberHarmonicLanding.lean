module

public import MandelbrotArea.FaberHarmonicLength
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
# Landing of almost every parameter ray by integration of the radial derivative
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

@[expose] public def land (θ : ℝ) :=
  (∫ r in (1/2:ℝ)..1, velocity θ r) + approach θ (1/2)

public lemma near_edge :
    ∀ᶠ r : ℝ in 𝓝[<] 1, (1:ℝ)/2 < r ∧ r < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
    self_mem_nhdsWithin

public lemma recovery (h : IntegrableOn (velocity θ) (Icc (1/2) 1))
    (p : 1/2 < r) (q : r < 1) :
    (∫ t in (1/2:ℝ)..r, velocity θ t) + approach θ (1/2) = approach θ r := by
  have e (t : ℝ) (b : t ∈ uIcc (1/2) r) :
      HasDerivAt (approach θ) (velocity θ t) t := by
    rw [uIcc_of_le p.le] at b
    exact move (lt_of_lt_of_le (by norm_num) b.1) (b.2.trans_lt q) θ
  have a : IntervalIntegrable (velocity θ) volume (1/2) r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.le]
    exact h.mono_set fun t b ↦ ⟨b.1.le,b.2.trans q.le⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt e a,sub_add_cancel]

public theorem landing :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (approach θ) (𝓝[<] 1) (𝓝 (land θ)) := by
  filter_upwards [length] with θ h
  have c : ContinuousOn (fun b ↦ ∫ t in (1/2:ℝ)..b, velocity θ t) (Icc (1/2) 1) := by
    have e := uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [← e] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval h
  have y : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝[Icc (1/2) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,Icc_mem_nhdsLT (by norm_num)⟩
  have a := (c 1 (right_mem_Icc.mpr (by norm_num))).tendsto.comp y
  exact (a.add_const (approach θ (1/2))).congr' (near_edge.mono
    (fun _ u ↦ recovery h u.1 u.2))
end Harmonic
end
end MandelbrotArea.Faber
