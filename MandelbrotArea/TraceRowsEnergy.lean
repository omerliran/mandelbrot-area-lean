module

public import MandelbrotArea.TraceRowsLimit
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
# The norm of the strong boundary value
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

public theorem norm_limit (h : Good c) :
    Tendsto (fun r : ℝ ↦ ∑' i, gap c r 0 i) (𝓝[<] 1) (𝓝 (Profile.response c)) := by
  have t : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have z : row c 1 = 0 := odd c 0
  rw [← (size h).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (f:=fun r i ↦ gap c r 0 i)
    (g:=fun i ↦ ‖row c (i+1)‖^2) (size h).summable (fun i ↦ ?_) ?_
  · have P := (((t.pow i).sub (tendsto_const_nhds (x:=(0:ℝ)^i))).pow 2).const_mul
      (‖row c (i+1)‖^2)
    cases i with
    | zero => simp [gap,z]
    | succ i => simpa [gap] using P
  filter_upwards [Dynamical.radii] with r u
  exact domination u.1.le u.2.le le_rfl zero_le_one _

public lemma center (h : Good c) : radial c 0 = 0 := by
  have Z : value c 0 = 0 := by
    have B : (0:ℂ) = ∑' _ : ℕ, (0:ℂ) := by simp
    unfold value
    refine Eq.trans ?_ B.symm
    apply tsum_congr
    intro i
    cases i with
    | zero => rw [show row c (0+1) = 0 from odd c 0,zero_mul]
    | succ i => simp
  apply Lp.ext
  filter_upwards [radial_eq h le_rfl zero_lt_one,Lp.coeFn_zero ℂ 2 σ] with θ e f
  rw [e,f,Pi.zero_apply]
  simp [signal,Z]

public theorem energy (h : Good c) {g : Angular} (e : Tendsto (radial c) (𝓝[<] 1) (𝓝 g)) :
    ‖g‖^2 = 2*π * Profile.response c := by
  have V := (norm_limit h).const_mul (2*π)
  refine tendsto_nhds_unique (e.norm.pow 2) (V.congr' ?_)
  filter_upwards [Dynamical.radii] with r u
  rw [← metric_formula h u.1.le u.2 le_rfl zero_lt_one,center h,dist_zero_right]
end Rows
end Tube

end
end MandelbrotArea.Periods.Backward
