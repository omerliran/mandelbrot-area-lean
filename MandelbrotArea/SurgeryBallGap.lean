module

public import MandelbrotArea.SurgeryHarnack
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
# Uniform exclusion of exact contacts throughout an inner fraction of each width disk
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


public theorem no_root (u : c ∉ attracting) (f : ¬Ample c) (b : 1 ≤ B) (l : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closedBall c δ, ∀ n : ℕ, 0 < n →
      (∀ z ∈ ball x (dist c x/L), ‖dyn z n‖ ≤ B) → point x 0 n ≠ 0 := by
  obtain ⟨δ,d,h⟩ := cost_near f u (show 0 < 2*B*L by positivity)
  refine ⟨δ,d,fun x m n p e k ↦ ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [point,zero_start] at k
  obtain ⟨V,rfl,v⟩ := Visits.LocalSize.hit k
  exact (h V m).not_ge (cost u l b p v e)

public lemma relative_inclusion (l : 0 < L) (t : s < 1)
    (v : y ∈ closedBall x (s*(dist c x/L))) :
    ball y (dist c y/((L+1)/(1-s))) ⊆ ball x (dist c x/L) := by
  let r := dist c x/L
  have p : 0 ≤ r := div_nonneg dist_nonneg l.le
  have w : dist y x ≤ s*r := mem_closedBall.mp v
  have h : dist c y ≤ (L+1)*r := by
    rw [add_mul,one_mul,show L*r = dist c x from mul_div_cancel₀ _ l.ne']
    exact (dist_triangle_right c y x).trans (add_le_add le_rfl
      (w.trans (mul_le_of_le_one_left p t.le)))
  have k : dist c y/((L+1)/(1-s)) ≤ (1-s)*r := by
    rw [div_div_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr t.le)).trans_eq (by ring)
  exact ball_subset_ball' (show _ ≤ r from (add_le_add k w).trans_eq (by ring))

public lemma gap_ball (u : c ∉ attracting) (f : ¬Ample c)
    (b : 1 ≤ B) (l : 0 < L) (t : s < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n x R}, 0 < n → R = dist c x/L → 0 < R →
      ball x R ⊆ ball c δ → (∀ z ∈ ball x R, ‖dyn z n‖ ≤ B) →
      ∀ y ∈ closedBall x (s*R), point y 0 n ≠ 0 := by
  obtain ⟨δ,d,h⟩ := no_root u f b (show 0 < (L+1)/(1-s) from
    div_pos (by positivity) (sub_pos.mpr t))
  refine ⟨δ,d,fun {n x R} p e q i a y m ↦ h y
    (ball_subset_closedBall (i (closedBall_subset_ball (mul_lt_of_lt_one_left q t) m))) n p
    (fun z v ↦ a z ?_)⟩
  subst R
  exact relative_inclusion l t m v

end Terminal

end
end MandelbrotArea.Periods.Surgery
