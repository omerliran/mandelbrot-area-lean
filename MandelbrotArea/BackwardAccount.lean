module

public import MandelbrotArea.BackwardWeight
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Adding the costs of the inverse steps in a prescribed orbit
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

@[expose] public def Regular (c : ℂ) (n : ℕ) :=
  ∀ i ≤ n, 0 < ‖dyn c i‖

public lemma regular (s : NoShort c n) : Regular c n := by
  intro i l
  exact pos_of_mul_pos_right (one_pos.trans_le (cubic (s.weaken l))) (by positivity)

public lemma advance (h : Pullback c w n R g) (m : g 0 = quad c z)
    (d : c ∉ g '' disk) : Inverse c w z (n+1) R := by
  refine Backward.extend h (Nat.le_succ _) ?_ ?_
  · rw [Nat.add_sub_cancel_left,iterate_one,m]
  intro j l
  have a : j = 0 := by omega
  subst j
  exact d

public lemma step_weight (h : Inverse c w (quad c z) n R) (m : 0 < ‖dyn c (n+1)‖)
    (p : 0 < ‖z‖) :
    ∃ s, Inverse c w z (n+1) s ∧
      (shell w s)⁻¹ ≤ (shell w R)⁻¹ + 8*‖dyn c (n+1)‖⁻¹/‖z‖^2 := by
  obtain ⟨g,h,u⟩ := h
  by_cases a : c ∈ g '' disk
  · obtain ⟨x,l,e⟩ := a
    have v : 0 < ‖x‖ := by
      rw [norm_pos_iff]
      rintro rfl
      rw [u,quad,add_eq_right] at e
      exact (pow_ne_zero 2 (norm_pos_iff.mp p)) e
    have y := mem_ball_zero_iff.mp l
    have k : c ∉ restrict g ‖x‖ '' disk := by
      rintro ⟨t,b,d⟩
      have w := inner v b
      have g := h.inj (mem_ball_zero_iff.mpr (w.trans y)) l (d.trans e.symm)
      exact w.ne (congrArg norm g)
    refine ⟨_,advance (narrow h v y) (by simpa [restrict] using u) k,
      loss w h.pos v y.le (sq_pos_of_pos p) ?_⟩
    rw [← div_eq_mul_inv,le_div_iff₀ m]
    exact recenter h l e u
  exact ⟨_,advance h u a,le_add_of_nonneg_right (by positivity)⟩

@[expose] public def account (c z : ℂ) : ℕ → ℝ
  | 0 => 0
  | n+1 => account c (quad c z) n + 8*‖dyn c (n+1)‖⁻¹ / ‖z‖^2

public lemma account_nonneg (c z : ℂ) (n : ℕ) : 0 ≤ account c z n := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [account]
    exact add_nonneg (ih _) (by positivity)

public theorem account_radius (s : Regular c n) (t : (quad c)^[n] z = w)
    (p : ∀ i < n, 0 < ‖(quad c)^[i] z‖) (d : 0 < R) :
    ∃ r, Inverse c w z n r ∧ (shell w r)⁻¹ ≤ (shell w R)⁻¹ + account c z n := by
  induction n generalizing z with
  | zero =>
    rw [iterate_zero_apply] at t
    subst z
    exact ⟨_,trivial_inverse w d,by simp [account]⟩
  | succ n ih =>
    rw [iterate_succ_apply] at t
    obtain ⟨r,h,u⟩ := ih (fun _ l ↦ s _ (Nat.le_succ_of_le l)) t
      (fun i l ↦ by rw [← iterate_succ_apply]; exact p _ (Nat.succ_lt_succ l))
    obtain ⟨a,b,y⟩ := step_weight h (s _ le_rfl) (p 0 (Nat.succ_pos n))
    refine ⟨a,b,?_⟩
    rw [account,← add_assoc]
    exact y.trans (add_le_add_left u _)

end
end MandelbrotArea.Periods.Backward
