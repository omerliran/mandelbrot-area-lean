module

public import MandelbrotArea.SurgeryBallGap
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
# Tiny returns propagate throughout the available parameter disks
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


public lemma point_analytic (n : ℕ) : AnalyticOnNhd ℂ (fun x ↦ point x 0 n) univ := by
  cases n with
  | zero => exact analyticOnNhd_const
  | succ n =>
    have e : (fun x ↦ point x 0 (n+1)) = critical n := by
      funext x
      exact zero_start _ _
    rw [e]
    exact fun _ _ ↦ (critical_entire _).analyticAt _

public theorem small_disk (u : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (l : 0 < L) (d : 0 ≤ s) (t : s < 1) (e : 0 < ε) :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧ ∀ {n : ℕ} {x : ℂ} {R : ℝ},
      0 < n → R = dist c x/L → 0 < R → ball x R ⊆ ball c δ →
      (∀ z ∈ ball x R, ‖dyn z n‖ ≤ B) → ‖point x 0 n‖ < σ →
      ∀ y ∈ closedBall x (s*R), point y 0 n ≠ 0 ∧ ‖point y 0 n‖ < ε := by
  let v := (s+1)/2
  have m : s < v := by unfold v; linarith
  have w := d.trans_lt m
  have k : v < 1 := by unfold v; linarith
  obtain ⟨δ₁,p,h⟩ := gap_ball u.exceptional_mem.2 f b l k
  obtain ⟨δ₂,q,g⟩ := Slope.all u b 0
  obtain ⟨σ,r,j⟩ := small_value (div_nonneg d w.le) ((div_lt_one w).mpr m) e 6
  refine ⟨min δ₁ δ₂,σ,lt_min p q,r,fun {n x R} y a z i o l₀ t₀ e₀ ↦ ?_⟩
  have a₀ := h y a z (i.trans (ball_subset_ball (min_le_left _ _))) o
  have y₀ := ball_subset_ball (x:=x) (mul_lt_of_lt_one_left z k).le
  have f₀ : ∀ y ∈ ball x (v*R), ‖point y 0 n‖ < 6 := by
    intro y e
    have e₁ := y₀ e
    have g₀ := g y (ball_subset_ball (min_le_right _ _) (i e₁)) n (o y e₁)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [point,zero_start]
    exact g₀ i (by omega)
  refine ⟨a₀ _ (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right m.le z.le) e₀),j (f:=fun y ↦ point y 0 n) (mul_pos w z)
    ((point_analytic n).mono (subset_univ _)) (fun _ i ↦ a₀ _ (ball_subset_closedBall i))
    f₀ l₀ ?_⟩
  rwa [← mul_assoc,div_mul_cancel₀ _ w.ne']

end Terminal

end
end MandelbrotArea.Periods.Surgery
