module

public import MandelbrotArea.DiskWordBasic

/-!
# Recording the significant gaps between two contacts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ}

/-- Removing the first significant gap decreases the finite count even
when the initial connector contains infinitely many contacts. -/
public theorem record_word (f : DiskFrames N D χ) (p : M ⊆ N) (k : M.Finite)
    (cL : ContinuousOn L (Icc 0 1)) (v : DiskHit M D L α a) (w : DiskHit M D L β b)
    (r : α ≤ β) : ∃ ω, PhysicalWord f p cL α a β b ω := by
  generalize count : (gapsWithin f p cL α β).ncard = n
  induction n using Nat.strong_induction_on generalizing α a with
  | h n ih =>
    rcases (gapsWithin f p cL α β).eq_empty_or_nonempty with quiet | active
    · obtain rfl := mark_of_quiet k v w r quiet
      exact ⟨[], .nil ⟨v, w, r, quiet⟩⟩
    obtain ⟨u, h, quiet⟩ := gapsWithin_first k active
    obtain ⟨y, z, g, e⟩ := h.1
    obtain rfl := mark_of_quiet k v g.left h.2.1 quiet
    obtain ⟨ω, rest⟩ := ih _ ((gapsWithin_fewer k h).trans_eq count) g.right h.2.2 rfl
    exact ⟨_, .cons ⟨v, g.left, h.2.1, quiet⟩ g e rest⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
