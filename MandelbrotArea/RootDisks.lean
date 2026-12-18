module

public import MandelbrotArea.LogarithmicLift
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
A signed analytic square root stays inside the chosen disk whenever
the squared value remains in the corresponding disk of radius
k times the difference of twice the base norm and k.
-/

open Set Filter Function Metric MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Backward

variable {a c z t : ℂ} {r R K : ℝ} {i n q : ℕ}
    {g f : ℂ → ℂ} {x v : ℕ → ℂ} {E : ℕ → ℝ}

lemma root_cost (x y : ℂ) :
    ‖y-x‖ * (2*‖x‖ - ‖y-x‖) ≤ ‖y^2-x^2‖ := by
  have u := norm_sub_norm_le (2*x) (y+x)
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by simp,show 2*x-(y+x) = x-y by ring,norm_sub_rev x y] at u
  rw [sq_sub_sq,norm_mul,mul_comm ‖y+x‖]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

public theorem root_disk (p : 0 < r) (b : K < ‖z‖)
    (h : AnalyticOnNhd ℂ f (ball c r)) (d : f c = z^2)
    (m : ∀ t ∈ ball c r, ‖f t - z^2‖ ≤ K*(2*‖z‖-K)) :
    ∃ g, AnalyticOnNhd ℂ g (ball c r) ∧ g c = z ∧
      ∀ t ∈ ball c r, g t ^ 2 = f t ∧ ‖g t-z‖ ≤ K := by
  have l : K*(2*‖z‖-K) < ‖z‖^2 := by
    linarith [sq_pos_of_pos (sub_pos.mpr b)]
  have v (t) (ht : t ∈ ball c r) : f t ≠ 0 := by
    intro e
    have w := (m _ ht).trans_lt l
    rw [e,zero_sub,norm_neg,norm_pow] at w
    exact lt_irrefl _ w
  obtain ⟨g,k,o,e⟩ : ∃ g, AnalyticOnNhd ℂ g (ball c r) ∧ g c = z ∧
      ∀ t ∈ ball c r, g t ^ 2 = f t := by
    obtain ⟨w,j,_,u⟩ := h.exists_root v (by decide : (2:ℕ) ≠ 0)
    rcases eq_or_eq_neg_of_sq_eq_sq z (w c) (d.symm.trans (u _ (mem_ball_self p))) with q|q
    · exact ⟨w,j,q.symm,fun t ht ↦ (u _ ht).symm⟩
    · exact ⟨-w,j.neg,q.symm,fun t ht ↦ by rw [Pi.neg_apply,neg_sq,← u _ ht]⟩
  have j (t) (ht : t ∈ ball c r) : ‖g t-z‖*(2*‖z‖-‖g t-z‖) ≤ K*(2*‖z‖-K) := by
    apply (root_cost z (g t)).trans
    rw [e t ht]
    exact m _ ht
  refine ⟨g,k,o,fun t ht ↦ ⟨e _ ht,?_⟩⟩
  have q : ‖g t-z‖ < ‖z‖ := by
    by_contra! a
    obtain ⟨x,hx,w⟩ := (convex_ball c r).isPreconnected.intermediate_value
      (mem_ball_self p) ht (k.continuousOn.sub continuousOn_const).norm
      (show ‖z‖ ∈ Icc ‖g c-z‖ ‖g t-z‖ from ⟨by simp [o],a⟩)
    change ‖g x-z‖ = ‖z‖ at w
    have i := j _ hx
    rw [w] at i
    linarith
  by_contra! a
  linarith [j _ ht,mul_pos (sub_pos.mpr a)
    (show 0 < 2*‖z‖-K-‖g t-z‖ by linarith)]

end Backward

end
end MandelbrotArea.Rigidity
