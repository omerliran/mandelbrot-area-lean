module

public import MandelbrotArea.OriginReadout
public import MandelbrotArea.OriginTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Comparing parameter and dynamical slopes

Use the chart coordinate w to set the parameter p(w). The displacement
condition allows arbitrary corrections along the finite orbit. The
same corrections work for a disk of initial points at fixed parameter.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i : ℕ} {r : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}

public structure Passage (c : ℂ) (n : ℕ) (G : ℕ → ℂ → ℂ) (r : ℝ) (p : ℂ → ℂ)
    : Prop extends StringOfDisks c n G where
  pos : 0 < r
  rad : r ≤ 1/8
  ana : AnalyticOnNhd ℂ p disk
  univ : InjOn p disk
  move : ∀ w : ℂ, ‖w‖ < r → ∃ s : ℕ → ℂ, G 0 w+s 0 = p w ∧ s n = 0 ∧ spent r (p w) G s n ≤ r/4

namespace Passage

variable (h : Passage c n G r p)
include h

public lemma wing (b : ‖w‖ < r) : w ∈ disk :=
  mem_ball_zero_iff.mpr (by linarith [h.rad])

public lemma orbit_end : Near r (G n) (critical n ∘ p) := by
  refine ⟨h.pos,fun z hz ↦ (critical_entire n).analyticAt _ |>.comp
    (h.ana z (h.wing (mem_ball_zero_iff.mp hz))),h.hol _ le_rfl,h.inj _ le_rfl,h.final,?_⟩
  intro w hw
  obtain ⟨s,d,l,v⟩ := h.move w hw
  obtain ⟨x,a,b,q⟩ := h.endpoint h.pos h.rad v hw l
  exact ⟨x,a,b,by rw [comp_apply,critical_eq,q,d]⟩

public lemma orbit_input (b : ‖w‖ < r) :
    ∃ u : ℂ, G 0 w+u = p w ∧
      Near r (G n) ((quad (p w))^[n] ∘ (fun x ↦ G 0 x + u)) := by
  obtain ⟨s,d,l,v⟩ := h.move w b
  refine ⟨_,d,h.pos,fun z hz ↦ (iterate_entire (p w) n _ (mem_univ _)).comp
    ((h.hol 0 (Nat.zero_le _) z (h.wing (mem_ball_zero_iff.mp hz))).add analyticAt_const),
    h.hol _ le_rfl,h.inj _ le_rfl,h.final,fun z hz ↦ h.endpoint h.pos h.rad v hz l⟩

public lemma slopes (u : ‖w‖ ≤ r/4) (e : critical n (p w) = 0) :
    dyn (p w) n ≠ 0 ∧
    ‖dyn (p w) n‖*‖deriv (G 0) w‖ ≤ 3/2*scale G n ∧
    ‖deriv (critical n) (p w)‖*‖deriv p w‖ ≤ 3/2*scale G n := by
  have b : ‖w‖ < r := by linarith [h.pos]
  have k := h.wing b
  have t := (h.orbit_end.slope u e).2
  rw [deriv_comp _ (critical_entire n _) (h.ana _ k).differentiableAt,norm_mul] at t
  obtain ⟨z,y,g⟩ := h.orbit_input b
  have l := g.slope u (by rw [comp_apply,y,← critical_eq,e])
  rw [deriv_comp _ (iterate_entire _ _ _ (mem_univ _)).differentiableAt
    (show DifferentiableAt ℂ (fun x ↦ G 0 x + z) w from
      (h.hol _ (Nat.zero_le _) _ k).differentiableAt.add_const _),
    deriv_add_const,y,(state _ _ _).2.deriv,norm_mul] at l
  exact ⟨norm_pos_iff.mp (pos_of_mul_pos_left l.1 (norm_nonneg _)),l.2,t⟩

end Passage

end
end MandelbrotArea.Rigidity.Moving
