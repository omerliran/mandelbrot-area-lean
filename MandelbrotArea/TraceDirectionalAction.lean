module

public import MandelbrotArea.TraceDirectionalSmooth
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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A simultaneous weak Hessian limit for all continuous multipliers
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
namespace Directional
open Weak Green
variable {μ τ : Space} {φ ψ : P → ℝ} {e a p : P}
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {V : Family} {h : P → ℝ}

public lemma slice_limit {L : Filter ℕ} {v : ℕ → Space}
    (t : Tendsto v L (𝓝 τ)) (b : Continuous h) (c : Continuous φ)
    (K : HasCompactSupport φ) :
    Tendsto (fun n ↦ slice (v n) h φ) L (𝓝 (slice τ h φ)) := by
  have M : HasCompactSupport (fun p ↦ h p * φ p) := K.mul_left
  obtain ⟨B,A⟩ := M.exists_bound_of_continuous (b.mul c)
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp t)
    (BoundedContinuousFunction.mkOfBound ⟨_,b.mul c⟩ (B+B) fun p q ↦
      (dist_le_norm_add_norm _ _).trans (add_le_add (A p) (A q)))

/-- The limit is simultaneous for every continuous multiplier and
every compactly supported twice continuously differentiable test. -/
public theorem action_limit (H : System μ V) :
    ∃ L : Filter ℕ, L.NeBot ∧ L ≤ atTop ∧ ∀ h ψ : P → ℝ,
      Continuous h → ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      Tendsto (fun n ↦ ∫ p in box, h p * wedge (approxGreen n) ψ p)
        L (𝓝 (action V h ψ)) := by
  obtain ⟨L,l,v,_,t⟩ := H.joint
  refine ⟨L,l,v,?_⟩
  intro h ψ b c K
  have A (e : P) (u : ‖e‖ ≤ 1) (a r d k : P) :=
    slice_limit (t e u) b (mix_cont c a r d k) (mix_compact K a r d k)
  simp_rw [← smooth_action b c]
  exact (((A coord unit_coord diag twist coord coord).add
    (A fiber unit_fiber diag twist fiber fiber)).sub
    ((A diag unit_diag diag 0 coord fiber).add
     (A twist unit_twist twist 0 coord fiber))).div_const _

public theorem full_exterior :
    ∃ μ : Space, ∃ V : Family, System μ V ∧
      ∀ ψ : P → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        Tendsto (exteriorTerm V ψ) atTop (𝓝 0) := by
  obtain ⟨μ,H⟩ := exists_limit
  obtain ⟨V,w⟩ := assemble H
  exact ⟨μ,V,w,fun _ ↦ exteriorTerm_zero w⟩
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
