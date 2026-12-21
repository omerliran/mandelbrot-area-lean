module

public import MandelbrotArea.TraceWideMass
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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A uniform trace estimate above the whole parameter disk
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

open Weak
variable {μ : Space}

/-- Points at which the finite tests matter are in the interior
of the fixed box, where the trace avoids strict trapping disks. -/
public lemma full : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space}, Limit μ →
    ∀ᵐ p ∂(μ : Measure (ℂ × ℂ)), ‖p.1‖ ≤ 3 → p ∈ Good h := by
  filter_upwards [free_good] with h G
  intro μ H
  filter_upwards [Loose.free_ae H] with p s e
  by_cases a : Confined p.1 p.2 (depth h)
  · apply G _ e
    apply s
    refine mem_interior_iff_mem_nhds.mpr ?_
    have K : ball (0:ℂ) 4 ×ˢ ball (0:ℂ) 4 ⊆ box :=
      prod_mono ball_subset_closedBall ball_subset_closedBall
    exact mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show p ∈ ball (0:ℂ) 4 ×ˢ ball (0:ℂ) 4 from
        ⟨mem_ball_zero_iff.mpr (by linarith),mem_ball_zero_iff.mpr
          (by linarith only [start a])⟩)) K
  exact Or.inl a

/-- One bound for all continuous graphs, including over M. Neither
the cutoff nor the right hand side depends on the graph or the limit. -/
public theorem estimate : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space}, Limit μ →
    ∀ {f : ℂ → ℂ}, Continuous f →
      (μ : Measure (ℂ × ℂ)) (near (ball 0 3) f (radius h)) ≤
        2 * (ENNReal.ofReal (envelope h)*NNReal.pi ^ 2) := by
  filter_upwards [full] with h A
  intro μ H f v
  have e (c : ℂ) (u : c ∈ ball (0:ℂ) 3) := (mem_ball_zero_iff.mp u).le
  have G : IsOpen (near (ball 0 3) f (radius h)) :=
    (isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist (v.comp continuous_fst)) continuous_const)
  obtain ⟨L,l,u,t⟩ := H.cluster
  refine le_trans (measure_mono_ae ?_) (open_bound (G.inter (good_open h)) t ?_)
  · filter_upwards [A H] with p D b using ⟨b,D (e _ b.1)⟩
  filter_upwards [(eventually_ge_atTop (depth h)).filter_mono u] with n b
  rw [model_eq]
  exact (domination n _).trans (both measurableSet_ball e b v.measurable)
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
