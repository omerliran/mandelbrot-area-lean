module

public import MandelbrotArea.SewBlockBasic

/-!
# Splitting a physical word at an arbitrary contact
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y : ℂ} {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β τ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem PhysicalWord.cut
    (v : PhysicalWord f p cL α a β b ω)
    (k : M.Finite) (h : τ ∈ Icc α β) (u : DiskHit M D L τ y) :
    ∃ l r, ω = l ++ r ∧ PhysicalWord f p cL α a τ y l ∧
      PhysicalWord f p cL τ y β b r := by
  induction v with
  | nil d =>
    have eq := d.mark k h u
    subst y
    exact ⟨[], [], rfl, .nil (d.part le_rfl h.2 h.1 d.left u),
      .nil (d.part h.1 le_rfl h.2 u d.right)⟩
  | @cons α β s t a b z ω d g e rest ih =>
    rcases le_or_gt τ s with before | after
    · have eq := d.mark k ⟨h.1, before⟩ u
      subst y
      exact ⟨[], _, rfl, .nil (d.part le_rfl before h.1 d.left u),
        .cons (d.part h.1 le_rfl before u d.right) g e rest⟩
    · have lower : t ≤ τ :=
        le_of_not_gt fun lt => g.clear τ ⟨after, lt⟩ y u.mark u.point
      obtain ⟨l, r, eq, first, last⟩ := ih ⟨lower, h.2⟩
      exact ⟨g.path cL f p :: l, r, congrArg (List.cons _) eq, .cons d g e first, last⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
