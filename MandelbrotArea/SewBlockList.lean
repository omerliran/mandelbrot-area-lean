module

public import MandelbrotArea.SewBlockBasic

/-!
# Realizing a cut of the recorded list at an actual contact
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ}
  {a b : ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem DiskHit.connector (t : DiskHit M D L α a) :
    Connector f p cL α α a := by
  refine ⟨t, t, le_rfl, eq_empty_of_forall_notMem ?_⟩
  rintro _ ⟨g, l, r⟩
  exact (activeGaps.lt g).not_ge (r.trans l)

public theorem PhysicalWord.cut_list
    {l r : List C(I,ℂ)} (v : PhysicalWord f p cL α a β b ω)
    (h : ω = l ++ r) :
    ∃ τ y, PhysicalWord f p cL α a τ y l ∧
      PhysicalWord f p cL τ y β b r := by
  induction l generalizing α a ω with
  | nil =>
    rw [List.nil_append] at h
    subst ω
    exact ⟨α, a, .nil v.ends.1.connector, v⟩
  | cons γ l ih =>
    rw [List.cons_append] at h
    cases v with
    | nil => cases h
    | cons u g e rest =>
      obtain ⟨rfl, tail⟩ := List.cons.inj h
      obtain ⟨τ, y, left, right⟩ := ih rest tail
      exact ⟨τ, y, .cons u g e left, right⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
