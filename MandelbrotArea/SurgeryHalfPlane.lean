module

public import MandelbrotArea.SurgeryAllWalls
import Mathlib.Analysis.Complex.Schwarz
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
# A scale-independent relative estimate on a parameter disk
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


open scoped ComplexConjugate

public lemma reflected (p : 0 < x.re) (q : 0 < y.re) :
    ‖x-y‖ ≤ ‖x+conj y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,← sub_eq_add_neg]
  nlinarith only [mul_pos p q]

public lemma projected (p : 0 < x.re) (q : 0 < y.re) (d : 0 ≤ s) (l : s < 1)
    (h : ‖x-y‖ ≤ s * ‖x+conj y‖) :
    (1-s)*y.re ≤ (1+s)*x.re := by
  have t := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply] at t
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,← sub_eq_add_neg] at t
  have v := mul_le_of_le_one_left (sq_nonneg (x.im-y.im))
    (show s^2 ≤ 1 by nlinarith only [d,l])
  have z : y.re-x.re ≤ s*(x.re+y.re) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [t,v]
  linarith only [z]

public lemma half_plane (p : 0 < R) (d : 0 ≤ s) (l : s < 1)
    (a : AnalyticOnNhd ℂ g (ball x R)) (u : ∀ z ∈ ball x R, 0 < (g z).re)
    (v : y ∈ closedBall x (s*R)) :
    (1-s)*(g x).re ≤ (1+s)*(g y).re := by
  have m := mem_ball_self (x:=x) p
  have r := closedBall_subset_ball (mul_lt_of_lt_one_left p l) v
  let H := fun z ↦ (g z-g x)/(g z+conj (g x))
  have k (z) (w : z ∈ ball x R) : g z + conj (g x) ≠ 0 := by
    intro h
    have b := congrArg Complex.re h
    rw [Complex.add_re,Complex.conj_re,Complex.zero_re] at b
    linarith only [u z w,u x m,b]
  have h : DifferentiableOn ℂ H (ball x R) := fun z w ↦
    (((a z w).sub analyticAt_const).div ((a z w).add analyticAt_const)
      (k z w)).differentiableAt.differentiableWithinAt
  have b : H x = 0 := by simp [H]
  have t : MapsTo H (ball x R) (closedBall (H x) 1) := by
    intro z w
    rw [mem_closedBall,b,dist_zero_right,show H z = _ from rfl,norm_div]
    exact div_le_one_of_le₀ (reflected (u z w) (u x m)) (norm_nonneg _)
  have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball h t r
  rw [b,dist_zero_right,show H y = _ from rfl,norm_div] at e
  refine projected (u y r) (u x m) d l ((div_le_iff₀
    (norm_pos_iff.mpr (k y r))).mp (e.trans ?_))
  rw [div_mul_eq_mul_div,div_le_iff₀ p,one_mul]
  exact mem_closedBall.mp v

end Terminal

end
end MandelbrotArea.Periods.Surgery
