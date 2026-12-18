module

public import MandelbrotArea.SurgeryInteriorDisk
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
# Concentrating every limiting contact at a true derivative wall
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


@[expose] public def wall (c : ℂ) (q : ℕ) (S : Set ℂ) (m : ℕ) (ε B L : ℝ) :=
  ∃ E, Passage c q S m (room c ε (m*q) B) L E ∧
    (∀ x ∈ E, point x 0 (m*q) ≠ 0) ∧
    ∃ x ∈ E, ∃ z ∈ ball c ε, 0 < dist c x ∧
      dist c x = L * dist x z ∧ ‖dyn z (m*q)‖ = B

public lemma short (l : 1 ≤ L) (d : dist c x = L * dist x z) :
    dist z c ≤ 2*dist c x := by
  have t := le_mul_of_one_le_left (dist_nonneg (x:=x) (y:=z)) l
  rw [← d] at t
  rw [dist_comm]
  linarith only [t,dist_triangle c x z]

public lemma actual (l : 1 ≤ L) (t : obstruction c q S m r B L)
    (g : r ≤ ε)
    (h : ∀ x ∈ closedBall c r, ‖point x 0 (m*q)‖ < σ →
      (∀ z ∈ ball x (dist c x/L), ‖dyn z (m*q)‖ ≤ B) → dist c x < r/2)
    (p : ‖point c 0 (m*q)‖ < σ) : wall c q S m ε B L := by
  obtain ⟨E,a,v,x,u,z,y,d,_,_,k⟩ := t
  have b : room c r (m*q) B ⊆ room c ε (m*q) B :=
    inter_subset_inter_left _ (ball_subset_ball g)
  have e : ‖point x 0 (m*q)‖ < σ :=
    (mem_closedBall_zero_iff.mp (inside _ (a.final x u))).trans_lt p
  have j := h x (ball_subset_closedBall (a.parameters u).1) e
    (fun z w ↦ (show ‖dyn z (m*q)‖ < B from (a.width x u w).2).le)
  have s := (short l d).trans_lt (show 2*dist c x < r by linarith only [j])
  exact ⟨E,⟨a.toTrace,a.parameters.trans b,fun x y ↦ (a.width x y).trans b⟩,v,x,u,
    z,mem_ball.mpr (s.trans_le g),y,d,k.resolve_left s.ne⟩

public theorem concentrate (u : c ∉ attracting) (f : ¬Ample c)
    (v : ThickAt (interior exceptional)ᶜ c) (l : 1 ≤ L) (b : 1 ≤ B)
    (e : 0 < ε) (d : 0 < η) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {q m S}, n = m*q → ‖point c 0 n‖ < σ →
      (∀ r : ℝ, 0 < r → r ≤ η → obstruction c q S m r B L) →
      wall c q S m ε B L := by
  obtain ⟨δ,p,h⟩ := local_shrinking u f v (one_pos.trans_le l) b
  let r := min δ (min ε η)
  have t : 0 < r := lt_min p (lt_min e d)
  obtain ⟨σ,k,y⟩ := h _ (half_pos t)
  refine ⟨σ,k,?_⟩
  filter_upwards [y] with n a q m S j w z
  subst n
  exact actual l (z r t ((min_le_right _ _).trans (min_le_right _ _)))
    ((min_le_right _ _).trans (min_le_left _ _))
    (fun _ i ↦ a _ (closedBall_subset_closedBall (min_le_left _ _) i)) w

end Terminal

end
end MandelbrotArea.Periods.Surgery
