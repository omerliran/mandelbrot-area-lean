module

public import MandelbrotArea.TraceAngleMean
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
# Bounded positive parts and radial limits of logarithms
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

public lemma sample (n : ℕ) : Shore.level (n+1) ∈ radii := by
  refine ⟨?_,(Shore.between _).2⟩
  unfold Shore.level
  rw [lt_sub_comm,div_lt_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

public lemma phase_norm (h : c ∈ M) (a : r ∈ radii) (θ : ℝ) :
    phase c r θ ≤ log 4 := by
  have u := Shore.positive a
  have A := Shore.spoke u a.2 θ
  have D : ‖c‖ ≤ 2 := critical_bound h 0
  apply Real.log_le_log (norm_pos_iff.mpr (nonzero h A.2))
  rw [Faber.Dynamical.off (norm_pos_iff.mp A.1),norm_mul]
  have v : circleMap 0 r θ ∈ annulus radii := by
    change ‖circleMap 0 r θ‖ ∈ radii
    rwa [norm_circleMap_zero,abs_of_pos u]
  exact (mul_le_of_le_one_left (norm_nonneg _) A.2.le).trans
    ((Shore.bounded h v).trans (max_le le_rfl (by linarith)))

public lemma finite (h : c ∈ M) (a : r ∈ radii) : Integrable (phase c r) σ :=
  ((regular h (Shore.positive a) a.2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

@[expose] public def edge (c : ℂ) (θ : ℝ) := log ‖Shore.land c θ‖

public lemma edge_measurable (c : ℂ) : Measurable (edge c) :=
  (Shore.measurable_fiber _).norm.log

public theorem edge_limit (h : c ∈ M) (w : ∀ᵐ θ ∂σ, Shore.land c θ ≠ 0) :
    ∀ᵐ θ ∂σ, Tendsto (fun n : ℕ ↦ phase c (Shore.level (n+1)) θ) atTop (𝓝 (edge c θ)) := by
  filter_upwards [Shore.landing h,w] with θ v y
  have T : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have A := T.mul v.norm
  rw [one_mul] at A
  refine Tendsto.comp (g:=fun r ↦ phase c r θ) ?_
    (Shore.to_edge.comp (tendsto_add_atTop_nat 1))
  refine (A.log (norm_ne_zero_iff.mpr y)).congr' ?_
  filter_upwards [Faber.Dynamical.radii] with r t
  have U := Shore.spoke t.1 t.2 θ
  rw [phase,Faber.Dynamical.off (norm_pos_iff.mp U.1),norm_mul,
    norm_circleMap_zero,abs_of_pos t.1,Shore.approach]
end Angle
end Tube

end
end MandelbrotArea.Periods.Backward
