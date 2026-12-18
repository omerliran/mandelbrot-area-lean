module

public import MandelbrotArea.SurgeryWall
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
# Failure of coverage forces recurrent terminal-segment crossings at every large level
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


@[expose] public def obstruction (c : ℂ) (q : ℕ) (S : Set ℂ) (m : ℕ)
    (r B L : ℝ) :=
  ∃ E, Passage c q S m (room c r (m*q) B) L E ∧
    (∀ x ∈ E, point x 0 (m*q) ≠ 0) ∧ ∃ x ∈ E, ∃ z, 0 < dist c x ∧
      dist c x = L * dist x z ∧ dist z c ≤ r ∧ ‖dyn z (m*q)‖ ≤ B ∧
      (dist z c = r ∨ ‖dyn z (m*q)‖ = B)

public lemma blocked (a : Perturb.Fixed c q U S η) (p : 1 < q)
    (u : c ∉ attracting) (l : 0 < L) (b : 1 ≤ B)
    (j : ∀ V : ↑components, q ∣ period V → 2*B*L < dist c (central V).val * jac V)
    (v : 0 < m) (k : closedBall 0 ‖point c 0 (m*q)‖ ⊆ U)
    (d : ‖dyn c (m*q)‖ < B) (e : 0 < r) (t : r ≤ η) :
    obstruction c q S m r B L := by
  obtain ⟨E,s,h,x,y,z,w,g⟩ := cross_width a p u l b j v k room_open
    ⟨mem_ball_self e,d⟩ (fun _ u ↦ ball_subset_ball t u.1)
    (fun z u ↦ (show ‖dyn z (m*q)‖ < B from u.2).le)
  obtain ⟨a,l⟩ := s.wall l y w g
  exact ⟨E,s,h,x,y,z,a,g,l⟩

/-- The same unbounded set of return times works for all physical radii
up to the persistence scale. The threshold in q may depend on L and B. -/
public theorem recurrent_passages :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c B L}, InfiniteReturns c → ¬Ample c → A ≤ B → 0 < L →
      ∀ᶠ q : ℕ in atTop, ∀ {U W}, Level c q U W →
        ∃ S η, Perturb.Fixed c q U S η ∧ ∀ ε : ℝ, 0 < ε →
          ∃ᶠ m : ℕ in atTop, ‖point c 0 (m*q)‖ < ε ∧ ‖dyn c (m*q)‖ < A ∧
            ∀ r : ℝ, 0 < r → r ≤ η → obstruction c q S m r B L := by
  obtain ⟨A,_,h⟩ := Tower.aligned
  refine ⟨max 1 A,le_max_left _ _,fun {c B L} u f hB l ↦ ?_⟩
  have b := (le_max_left _ _).trans hB
  filter_upwards [late f (show 0 < 2*B*L by positivity)] with q j U W a
  obtain ⟨S,η,y⟩ := Perturb.fixed a
  have t : (0:ℂ) ∈ U := a.critical 0
  obtain ⟨δ,d,g⟩ := Metric.isOpen_iff.mp a.restriction.open_source _ t
  refine ⟨S,η,y,fun ε e ↦ ?_⟩
  apply ((h u a _ (lt_min e d)).and_eventually (eventually_gt_atTop 0)).mono
  rintro m ⟨⟨v,s⟩,p⟩
  have w := s.trans_le (le_max_right 1 A)
  exact ⟨(lt_min_iff.mp v).1,w,fun _ r z ↦ blocked y a.period u.exceptional_mem.2 l b j p
    ((closedBall_subset_ball (lt_min_iff.mp v).2).trans g) (w.trans_le hB) r z⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
