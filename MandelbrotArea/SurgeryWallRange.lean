module

public import MandelbrotArea.SurgerySlopeWall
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
# Every prescribed derivative threshold in a compact interval occurs on the same rows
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


public lemma retain (a : Perturb.Fixed c q U S η) (k : Level c q U W)
    (u : c ∉ attracting) (b : 1 ≤ B)
    (j : ∀ V : ↑components, q ∣ period V → 2*B*L < dist c (central V).val * jac V)
    (v : 0 < m) (h : closedBall 0 ‖point c 0 (m*q)‖ ⊆ U)
    (g : r ≤ ε) (p : 0 < r) (d : r ≤ η)
    (y : ∀ x ∈ closedBall c r, ‖point x 0 (m*q)‖ < σ →
      (∀ z ∈ ball x (dist c x/L), ‖dyn z (m*q)‖ ≤ B) → dist c x < r/2)
    (z : ‖point c 0 (m*q)‖ < σ)
    {B' L' : ℝ} (e : ‖dyn c (m*q)‖ < B') (b' : B' ∈ Icc 1 B) (l' : L' ∈ Icc 1 L) :
    wall c q S m ε B' L' := by
  have b₀ := b'.1
  have l₀ := one_pos.trans_le l'.1
  have r₀ : 2*B'*L' ≤ 2*B*L := by
    gcongr
    · exact b'.2
    exact l'.2
  refine actual l'.1 (blocked a k.period u l₀ b₀ (fun V e ↦ r₀.trans_lt (j V e))
    v h e p d) g ?_ z
  intro x m t w
  exact y _ m t (fun _ r ↦ (w _ (ball_subset_ball
    (div_le_div_of_nonneg_left dist_nonneg l₀ l'.2) r)).trans b'.2)

public theorem wall_range (k : Level c q U W) (u : c ∉ attracting) (f : ¬Ample c)
    (t : ThickAt (interior exceptional)ᶜ c) (l : 1 ≤ L) (b : 1 ≤ B)
    (j : ∀ V : ↑components, q ∣ period V → 2*B*L < dist c (central V).val * jac V) :
    ∃ S η, Perturb.Fixed c q U S η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ m : ℕ in atTop, ‖point c 0 (m*q)‖ < σ →
        ∀ B' ∈ Icc 1 B, ‖dyn c (m*q)‖ < B' →
        ∀ L' ∈ Icc 1 L, wall c q S m ε B' L' := by
  obtain ⟨S,η,a⟩ := Perturb.fixed k
  obtain ⟨δ,p,y⟩ := local_shrinking u f t (one_pos.trans_le l) b
  obtain ⟨R,i,w⟩ := Metric.isOpen_iff.mp k.restriction.open_source _ (k.critical 0)
  refine ⟨S,η,a,fun ε e ↦ ?_⟩
  let r := min δ (min ε η)
  have v : 0 < r := lt_min p (lt_min e a.positive)
  obtain ⟨σ,d,h⟩ := y _ (half_pos v)
  obtain ⟨N,o⟩ := eventually_atTop.mp h
  refine ⟨min R σ,lt_min i d,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with m n z h B' b' a' L' l'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have m₀ := o _ (n.trans (Nat.le_mul_of_pos_right m k.pos))
  exact retain a k u b j z ((closedBall_subset_ball h₁).trans w)
    ((min_le_right _ _).trans (min_le_left ε η)) v
    ((min_le_right _ _).trans (min_le_right ε η))
    (fun _ g ↦ m₀ _ (closedBall_subset_closedBall (min_le_left _ _) g)) h₂ a' b' l'

end Terminal

end
end MandelbrotArea.Periods.Surgery
