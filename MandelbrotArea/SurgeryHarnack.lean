module

public import MandelbrotArea.SurgeryHalfPlane
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Sharp transfer of a small nonzero terminal value through relative parameter disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma harnack (p : 0 < R) (d : 0 ≤ s) (l : s < 1)
    (a : AnalyticOnNhd ℂ f (ball x R)) (u : ∀ z ∈ ball x R, f z ≠ 0)
    (b : ∀ z ∈ ball x R, ‖f z‖ < A) (v : y ∈ closedBall x (s*R)) :
    (1-s)*(Real.log A - Real.log ‖f x‖) ≤
      (1+s)*(Real.log A - Real.log ‖f y‖) := by
  obtain ⟨g,h,_,e⟩ := a.exists_log u
  have m := mem_ball_self (x:=x) p
  have r := closedBall_subset_ball (mul_lt_of_lt_one_left p l) v
  let H := fun z ↦ ((Real.log A : ℝ) : ℂ) - g z
  have k (z) (w : z ∈ ball x R) : (H z).re = Real.log A - Real.log ‖f z‖ := by
    unfold H
    rw [Complex.sub_re,Complex.ofReal_re,e _ w,Complex.norm_exp,Real.log_exp]
  have t : ∀ z ∈ ball x R, 0 < (H z).re := by
    intro z w
    rw [k z w]
    exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (u z w)) (b z w))
  have j := half_plane (g:=H) p d l (fun z w ↦ analyticAt_const.sub (h z w)) t v
  rwa [k _ m,k _ r] at j

public theorem small_value (d : 0 ≤ s) (l : s < 1) (e : 0 < ε) (A : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ {x y : ℂ} {R : ℝ} {f : ℂ → ℂ}, 0 < R →
      AnalyticOnNhd ℂ f (ball x R) → (∀ z ∈ ball x R, f z ≠ 0) →
      (∀ z ∈ ball x R, ‖f z‖ < A) → ‖f x‖ < σ →
      y ∈ closedBall x (s*R) → ‖f y‖ < ε := by
  let α := (1+s)*(Real.log A - Real.log ε)/(1-s)
  refine ⟨Real.exp (Real.log A-α),Real.exp_pos _,fun {x y R f} p a u b t v ↦ ?_⟩
  have k := harnack p d l a u b v
  have j := Real.log_lt_log (norm_pos_iff.mpr (u x (mem_ball_self p))) t
  rw [Real.log_exp] at j
  have m := (div_lt_iff₀' (sub_pos.mpr l)).mp (show α < Real.log A - Real.log ‖f x‖ by
    linarith only [j])
  have v₀ := lt_of_mul_lt_mul_left (m.trans_le k) (show 0 ≤ 1+s by positivity)
  by_contra! h
  exact v₀.not_ge (sub_le_sub_left (Real.log_le_log e h) _)

end Terminal

end
end MandelbrotArea.Periods.Surgery
