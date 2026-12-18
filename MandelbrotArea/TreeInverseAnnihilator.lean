module

public import MandelbrotArea.TreeInverseProjection
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A bounded product with the determinant annihilates every continuous analytic multiplier
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

open Renorm

variable {B : ℝ} {b : ℕ → ℂ}

/-- The disk algebra has no nonzero multiplier sending the determinant
of an infinitely renormalizable parameter to a bounded function. -/
public theorem annihilator (s : InfiniteReturns c) (v : AnalyticOnNhd ℂ f (ball 0 1))
    (h : ContinuousOn f (closedBall 0 1))
    (p : ∀ z : ℂ, ‖z‖ < 1 → ‖determinant c z‖ * ‖f z‖ ≤ B) :
    EqOn f (fun _ ↦ 0) (closedBall 0 1) := by
  have b (w : ℂ) (e : w ∈ frontier (ball (0:ℂ) 1)) : ‖f w‖ ≤ 0 := by
    rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at e
    by_contra! y
    have k := half_pos y
    have d := (h w (mem_closedBall_zero_iff.mpr e.le)).norm.eventually
      (lt_mem_nhds (half_lt_self y))
    obtain ⟨r,t,x⟩ := Metric.mem_nhdsWithin_iff.mp d
    obtain ⟨u,⟨a,i⟩,j⟩ := no_bounded_arc s e t (B/(‖f w‖/2))
    have l : ‖f w‖/2 < ‖f u‖ := x ⟨a,ball_subset_closedBall i⟩
    exact (p u (mem_ball_zero_iff.mp i)).not_gt
      (((div_lt_iff₀ k).mp j).trans_le (mul_le_mul_of_nonneg_left l.le (norm_nonneg _)))
  rw [← closure_ball _ one_ne_zero] at h ⊢
  intro z m
  have t := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨v.differentiableOn,h⟩ b m
  exact norm_eq_zero.mp (le_antisymm t (norm_nonneg _))

public lemma summable_vanishes (s : InfiniteReturns c) (u : Summable b)
    (p : ∀ z : ℂ, ‖z‖ < 1 → ‖determinant c z‖ * ‖analyticSum b z‖ ≤ B) :
    ∀ i, b i = 0 := by
  have h (i : ℕ) (z : ℂ) (y : ‖z‖ ≤ 1) : ‖z^i * b i‖ ≤ ‖b i‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) y)
  have l (z : ℂ) (y : ‖z‖ < 1) : Summable (fun i ↦ z^i * b i) :=
    u.norm.of_norm_bounded (fun i ↦ h i z y.le)
  have v : AnalyticOnNhd ℂ (analyticSum b) (ball 0 1) := fun _ m ↦
    sum_analytic l (mem_ball_zero_iff.mp m)
  have e : ContinuousOn (analyticSum b) (closedBall 0 1) :=
    continuousOn_tsum (f:=fun i z ↦ z^i * b i) (fun _ ↦ by fun_prop) u.norm
      (fun i z m ↦ h i z (mem_closedBall_zero_iff.mp m))
  have a := annihilator s v e p
  have j : analyticSum b =ᶠ[𝓝 0] fun _ ↦ (0:ℂ) :=
    (eventually_mem_set.mpr (closedBall_mem_nhds (0:ℂ) one_pos)).mono fun _ m ↦ a m
  intro i
  rw [← sum_coeff l i,coeff_congr j]
  simp [MandelbrotArea.coeff]

end
end MandelbrotArea.Periods.Susceptibility
