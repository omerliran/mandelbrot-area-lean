module

public import MandelbrotArea.SurgeryNearTerminal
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
# The entire inner tube of a terminal passage keeps all earlier returns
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


@[expose] public def retained (c : ℂ) (q : ℕ) (S : Set ℂ) (m : ℕ)
    (L s ε : ℝ) (E : Set ℂ) :=
  ∀ x ∈ E, ∀ y ∈ closedBall x (s*(dist c x/L)),
    point y 0 (m*q) ≠ 0 ∧ ‖point y 0 (m*q)‖ < ε ∧
      ∀ i < m, point y 0 (i*q) ∈ S

public theorem full_tube (a : Perturb.Fixed c q U S η) (k : Level c q U W)
    (u : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) (l : 0 < L)
    (d : 0 ≤ s) (t : s < 1) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r m E}, 0 < m → r ≤ δ → ‖point c 0 (m*q)‖ < δ →
      Passage c q S m (room c r (m*q) B) L E → retained c q S m L s ε E := by
  obtain ⟨R,p,j⟩ := Metric.isOpen_iff.mp k.restriction.open_source _ (k.critical 0)
  obtain ⟨δ,σ,h,v,g⟩ := small_disk u f b l d t (lt_min e p)
  refine ⟨min (min δ η) (min σ (min ε R)),lt_min (lt_min h a.positive)
    (lt_min v (lt_min e p)),fun {r m E} m₀ r₀ z₀ P x y z w ↦ ?_⟩
  have n := Nat.mul_pos m₀ k.pos
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp (r₀.trans (min_le_left _ _))
  have z₁ := z₀.trans_le (min_le_right _ _)
  have h₀ (x) (y : x ∈ E) : ‖point x 0 (m*q)‖ < min σ (min ε R) :=
    (mem_closedBall_zero_iff.mp (inside _ (P.final x y))).trans_lt z₁
  rcases dist_nonneg (x:=c) (y:=x) |>.eq_or_lt with z₂|z₂
  · rw [← z₂,zero_div,mul_zero,closedBall_zero,mem_singleton_iff] at w
    subst z
    refine ⟨?_,(lt_min_iff.mp (lt_min_iff.mp (h₀ _ y)).2).1,fun _ i ↦ P.past _ i _ y⟩
    rw [← dist_eq_zero.mp z₂.symm]
    obtain ⟨i,j⟩ := Nat.exists_eq_succ_of_ne_zero n.ne'
    rw [j,point,zero_start]
    exact u.no_center _
  have b₀ := div_pos z₂ l
  let T := closedBall x (s*(dist c x/L))
  have w₀ : T ⊆ room c r (m*q) B :=
    (closedBall_subset_ball (mul_lt_of_lt_one_left b₀ t)).trans (P.width x y)
  have k₀ := g n rfl b₀
    (fun _ m ↦ ball_subset_ball r₁ (P.width x y m).1)
    (fun z m ↦ (show ‖dyn z _‖ < B from (P.width x y m).2).le)
    (lt_min_iff.mp (h₀ _ y)).1
  refine ⟨(k₀ _ w).1,(lt_min_iff.mp (k₀ _ w).2).1,fun i i₀ ↦ ?_⟩
  have c₀ : IsPreconnected (E ∪ T) := IsPreconnected.union x y
    (mem_closedBall_self (mul_nonneg d b₀.le)) P.connected
    (convex_closedBall _ _).isPreconnected
  apply a.no_exit (m:=m) c₀ (Or.inl P.start)
    (fun _ h ↦ ball_subset_ball r₂ (union_subset P.parameters w₀ h).1) _ i₀ z (Or.inr w)
  intro z m
  apply j
  apply mem_ball_zero_iff.mpr
  rcases m with m|m
  · exact (lt_min_iff.mp (lt_min_iff.mp (h₀ _ m)).2).2
  exact (lt_min_iff.mp (k₀ _ m).2).2

end Terminal

end
end MandelbrotArea.Periods.Surgery
