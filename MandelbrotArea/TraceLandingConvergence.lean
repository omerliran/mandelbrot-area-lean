module

public import MandelbrotArea.TraceLandingLength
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
# Almost everywhere convergence on every connected fiber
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

@[expose] public def boundaryValue (c : ℂ) (θ : ℝ) :=
  (∫ r in (1/2:ℝ)..1, velocity c θ r) + approach c θ (1/2)

public lemma recovery (v : c ∈ M) (h : IntegrableOn (velocity c θ) (Icc (1/2) 1))
    (p : 1/2 < r) (q : r < 1) :
    (∫ t in (1/2:ℝ)..r, velocity c θ t) + approach c θ (1/2) = approach c θ r := by
  have e (t : ℝ) (b : t ∈ uIcc (1/2) r) :
      HasDerivAt (approach c θ) (velocity c θ t) t := by
    rw [uIcc_of_le p.le] at b
    exact move v (lt_of_lt_of_le (by norm_num) b.1) (b.2.trans_lt q) θ
  have a : IntervalIntegrable (velocity c θ) volume (1/2) r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.le]
    exact h.mono_set fun t b ↦ ⟨b.1.le,b.2.trans q.le⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt e a,sub_add_cancel]

public theorem converges (v : c ∈ M) :
    ∀ᵐ θ ∂volume.restrict angles, Tendsto (approach c θ) (𝓝[<] 1) (𝓝 (boundaryValue c θ)) := by
  filter_upwards [length v] with θ h
  have D : ContinuousOn (fun b ↦ ∫ t in (1/2:ℝ)..b, velocity c θ t) (Icc (1/2) 1) := by
    have e := uIcc_of_le (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [← e] at h ⊢
    exact intervalIntegral.continuousOn_primitive_interval h
  have y : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝[Icc (1/2) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,Icc_mem_nhdsLT (by norm_num)⟩
  have a := (D 1 (right_mem_Icc.mpr (by norm_num))).tendsto.comp y
  exact (a.add_const (approach c θ (1/2))).congr' (near_edge.mono
    (fun _ u ↦ recovery v h u.1 u.2))
end Shore
end Tube

end
end MandelbrotArea.Periods.Backward
