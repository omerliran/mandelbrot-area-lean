module

public import MandelbrotArea.TraceRowsWave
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
# Angular differences at any two radii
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

@[expose] public def gap (c : ℂ) (r s : ℝ) (i : ℕ) :=
  ‖row c (i+1)‖^2 * (r^i-s^i)^2

public theorem parseval (h : Good c) (a : 0 ≤ r) (b : r < 1)
    (u : 0 ≤ s) (v : s < 1) :
    HasSum (gap c r s)
      (circleAverage (fun z ↦ ‖wave c r z - wave c s z‖^2) 0 1) := by
  let g := fun z ↦ wave c r z - wave c s z
  let B := fun i ↦ row c (i+1)*((r:ℂ)^i-(s:ℂ)^i)
  have A (z : ℂ) (e : ‖z‖ = 1) : HasSum (fun i ↦ B i*z^i) (g z) := by
    refine ((wave_series h a b z e).sub (wave_series h u v z e)).congr_fun fun i ↦ ?_
    dsimp only [B]
    rw [mul_sub,sub_mul]
  have d : ContinuousOn g (sphere 0 1) :=
    (wave_continuous h a b).sub (wave_continuous h u v)
  have L := Complex.reCLM.hasSum (cross A A)
  rw [← Complex.reCLM.circleAverage_comp_comm
    (ContinuousOn.circleIntegrable (f:=fun z ↦ g z * conj (g z)) zero_le_one (d.mul d.star))] at L
  simp only [comp_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.reCLM_apply,Complex.ofReal_re] at L
  refine L.congr_fun fun i ↦ ?_
  dsimp only [B]
  rw [gap,norm_mul,mul_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

public theorem distance (h : Good c) (a : 0 ≤ r) (b : r < 1)
    (u : 0 ≤ s) (v : s < 1) :
    (∫ θ, ‖signal c r θ - signal c s θ‖^2 ∂σ) = 2*π * ∑' i, gap c r s i := by
  simp_rw [signal_wave,σ]
  rw [Harmonic.angular_integral (fun z ↦ ‖wave c r z-wave c s z‖^2),
    (parseval h a b u v).tsum_eq]
end Rows
end Tube

end
end MandelbrotArea.Periods.Backward
