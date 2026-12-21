module

public import MandelbrotArea.TraceAngleDouble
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
# Landing conjugates angle doubling to the quadratic map almost everywhere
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


public lemma periodic : Periodic Faber.turn (2*π) := by
  intro θ
  unfold Faber.turn
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul,Complex.exp_periodic]

public lemma twice_turn (θ : ℝ) : Faber.turn (twice θ) = (Faber.turn θ)^2 := by
  have E : (twice θ : Circle) = ((θ+θ : ℝ) : Circle) := by
    rw [twice,coe_rep,two_smul,AddCircle.coe_add]
  have D := congrArg periodic.lift E
  rw [periodic.lift_coe,periodic.lift_coe] at D
  rw [D,Faber.turn,Faber.turn,Complex.ofReal_add,add_mul,Complex.exp_add,pow_two]

public lemma square (r θ : ℝ) :
    circleMap 0 (r^2) (twice θ) = (circleMap 0 r θ)^2 := by
  simp only [circleMap_zero,Complex.ofReal_pow,mul_pow]
  rw [show Complex.exp ((twice θ : ℂ)*Complex.I) = _ from twice_turn θ]
  rfl

public lemma equation (h : c ∈ M) (u : 0 < r) (v : r < 1) (θ : ℝ) :
    Shore.approach c (twice θ) (r^2) = quad c (Shore.approach c θ r) := by
  have A := Shore.spoke u v θ
  rw [Shore.approach,Shore.approach,square,quad]
  exact Faber.Dynamical.segment (by rw [Faber.Dynamical.height,critical_height h];exact A.2)
    (norm_pos_iff.mp A.1)

public lemma squares :
    Tendsto (fun r : ℝ ↦ r^2) (𝓝[<] 1) (𝓝[<] 1) := by
  have T : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using T.pow 2,?_⟩
  filter_upwards [Faber.Dynamical.radii] with r u
  exact pow_lt_one₀ u.1.le u.2 (by decide : 2 ≠ 0)

public theorem conjugacy (h : c ∈ M) :
    ∀ᵐ θ ∂σ, Shore.land c (twice θ) = quad c (Shore.land c θ) := by
  filter_upwards [Shore.landing h,doubling.quasiMeasurePreserving.ae (Shore.landing h)] with θ v w
  have D := (quad_deriv c _).continuousAt.tendsto.comp v
  exact tendsto_nhds_unique (w.comp squares) (D.congr' (Faber.Dynamical.radii.mono
    fun _ t ↦ (equation h t.1 t.2 θ).symm))
end Angle
end Tube

end
end MandelbrotArea.Periods.Backward
