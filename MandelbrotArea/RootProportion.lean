module

public import MandelbrotArea.PropagationLoss
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A positive fraction of the roots in a boundary neighborhood

All constants are independent of the choice of the shorter index.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public structure Patch (x z : ℂ) (R r A : ℝ) (m : ℕ) : Prop where
  inside : 0 < r
  nested : r ≤ R
  positive : 0 < A
  outer : ∀ w ∈ ball x R, ‖w‖ ≤ 3
  inner : ball x r ⊆ M
  start : ∀ n k : ℕ, Real.exp (-A) ≤ ‖equation n k x‖
  separate : ∀ w ∈ ball x r, ∀ a, ∀ n k : ℕ, k ≤ n → a ∈ params n k →
    Real.exp (-A) ≤ dist w a
  close : z ∈ ball x (R/8)
  large : ∀ n k : ℕ, k ≤ n+m → Real.exp (2^n) ≤ ‖equation (n+m) k z‖

namespace Patch
variable (h : Patch x z R r A m)
include h

public theorem count :
    ∃ K : ℝ, 0 < K ∧ ∀ n k : ℕ, k ≤ n+m → ∀ s : Finset ℂ, s ⊆ params (n+m) k →
      (∀ a ∈ ball x R, a ∈ params (n+m) k → a ∈ s) →
      (2:ℝ)^(n+m) ≤ K * ((s.card:ℝ)+1) := by
  obtain ⟨K,p,b⟩ := expense x h.inside h.nested m
  have v := h.positive
  have y := h.inside.trans_le h.nested
  refine ⟨K*(A+10),by positivity,fun n k l s u d ↦ ?_⟩
  obtain ⟨f,a,e⟩ := outer_log _ _ d
  have inx : x ∈ ball x R := mem_ball_self y
  have inz : z ∈ ball x R := ball_subset_ball (by linarith : R/8 ≤ R) h.close
  have equation_at (w : ℂ) (hw : w ∈ ball x R) :
      ‖equation (n+m) k w‖ = Real.exp (f w).re * ‖factors s w‖ := by
    rw [split l u,norm_mul,e _ hw]
  have loss (w : ℂ) (hw : w ∈ ball x R) :
      ‖equation (n+m) k w‖ ≤ Real.exp ((f w).re + s.card*5) := by
    rw [equation_at _ hw,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (high_factors l (h.outer w hw) u) (Real.exp_pos _).le
  have gain (w : ℂ) (hw : w ∈ ball x r) : (f w).re - s.card*A ≤ 4 := by
    rw [← Real.exp_le_exp,sub_eq_add_neg,Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (low_factors (s:=s)
      (fun a ha ↦ h.separate _ hw a _ _ l (u ha))) (Real.exp_pos _).le).trans ?_
    rw [← equation_at w (ball_subset_ball h.nested hw)]
    exact (small_value (h.inner hw) _ _).trans (by linarith [Real.add_one_le_exp 4])
  have lo := Real.exp_le_exp.mp ((h.start _ _).trans (loss _ inx))
  rw [mul_assoc]
  refine b f _ (by positivity) n a (fun w hw ↦ ?_) (fun w hw ↦ ?_) z h.close ?_
  · have c : ((params (n+m) k \ s).card:ℝ) ≤ 2^(n+m) := by
      exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s:=params (n+m) k) (t:=s))).trans_eq
        (card l)
    have t := high_factors l (h.outer _ hw)
      (show params (n+m) k \ s ⊆ params (n+m) k from Finset.sdiff_subset)
    rw [e _ hw,Real.exp_le_exp] at t
    linarith [mul_nonneg v.le (Nat.cast_nonneg (α:=ℝ) s.card),Nat.cast_nonneg (α:=ℝ) s.card]
  · linarith [gain w hw,Nat.cast_nonneg (α:=ℝ) s.card]
  · have t := Real.exp_le_exp.mp ((h.large n k l).trans (loss _ inz))
    linarith [gain _ (mem_ball_self h.inside),Nat.cast_nonneg (α:=ℝ) s.card]

end Patch

end
end MandelbrotArea.Periods.CenterCount
