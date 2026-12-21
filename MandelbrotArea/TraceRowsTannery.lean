module

public import MandelbrotArea.TraceRowsParseval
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

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The two-radius error tends to zero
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
namespace Rows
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

variable {μ μ' : Weak.Space} {V V' : Directional.Family} {Y : ℂ × ℝ → ℂ}

open Faber Faber.Dynamical Faber.Profile
open Finset (range)
open Angle (σ)
open scoped ComplexConjugate
variable {B D : ℕ → ℂ}

open Periods.RadialSum.TracePair.Rotation (cross)
open Real (circleAverage)
open scoped InnerProductSpace

public lemma size (h : Good c) :
    HasSum (fun i ↦ ‖row c (i+1)‖^2) (Profile.response c) := by
  rw [hasSum_nat_add_iff (f:=fun i ↦ ‖row c i‖^2)]
  simpa [first,Good] using h

public lemma domination (a : 0 ≤ r) (b : r ≤ 1) (u : 0 ≤ s) (v : s ≤ 1) (c : ℂ) (i : ℕ) :
    ‖gap c r s i‖ ≤ ‖row c (i+1)‖^2 := by
  have L := pow_nonneg a i
  have H := pow_le_one₀ a b (n:=i)
  have X := pow_nonneg u i
  have Y := pow_le_one₀ u v (n:=i)
  rw [gap,Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

public theorem zero_gap (h : Good c) :
    Tendsto (fun p : ℝ × ℝ ↦ ∑' i, gap c p.1 p.2 i)
      ((𝓝[<] 1) ×ˢ (𝓝[<] 1)) (𝓝 0) := by
  have t : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have L : Tendsto (fun p : ℝ × ℝ ↦ ∑' i, gap c p.1 p.2 i)
      ((𝓝[<] 1) ×ˢ (𝓝[<] 1)) (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (𝓕:=((𝓝[<] (1:ℝ)) ×ˢ (𝓝[<] (1:ℝ))))
      (g:=fun _ : ℕ ↦ (0:ℝ)) (f:=fun (p : ℝ × ℝ) i ↦ gap c p.1 p.2 i)
      (size h).summable (fun i ↦ ?_) ?_
    · simpa [gap,comp_def] using
        ((((t.comp (tendsto_fst (g:=𝓝[<] (1:ℝ)))).pow i).sub
          ((t.comp (tendsto_snd (f:=𝓝[<] (1:ℝ)))).pow i)).pow 2).const_mul
          (‖row c (i+1)‖^2)
    filter_upwards [Dynamical.radii.prod_mk Dynamical.radii] with p H
    exact domination H.1.1.le H.1.2.le H.2.1.le H.2.2.le _
  simpa using L
end Rows
end Tube

end
end MandelbrotArea.Periods.Backward
