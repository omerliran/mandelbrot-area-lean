module

public import MandelbrotArea.SweepFrameBasic

/-!
# Separating the two sides of a sweep trace
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {M : Set ℂ} {z : ℂ}
variable (W : Sweep Λ M)

public theorem Sweep.cover (l : Λ) (b : I) :
    (W.atPt l '' seamSquare) \ W.trace b ⊆
      (W.atPt l '' (Ioo 0 b ×ˢ Ioo 0 1)) ∪ (W.atPt l '' (Ioo b 1 ×ˢ Ioo 0 1)) := by
  rintro _ ⟨⟨⟨u, t⟩, h, rfl⟩, off⟩
  have ne : u ≠ b := mt (W.in_trace l u h.2).mpr off
  rcases lt_or_gt_of_ne ne with before | after
  · exact Or.inl ⟨(u, t), ⟨⟨h.1.1, before⟩, h.2⟩, rfl⟩
  · exact Or.inr ⟨(u, t), ⟨⟨after, h.1.2⟩, h.2⟩, rfl⟩

public theorem Sweep.inside (l : Λ) (b : I) (h : z ∈ (W.atPt l '' seamSquare) ∩ W.trace b) :
    ∃ t ∈ Ioo (0 : I) 1, W.atPt l (b,t) = z := by
  obtain ⟨⟨⟨u, t⟩, v, rfl⟩, mem⟩ := h
  have eq : u = b := (W.in_trace l u v.2).mp mem
  subst u
  exact ⟨t, v.2, rfl⟩

public theorem Sweep.off (l : Λ) (b : I) (A : Set I) (n : b ∉ A) :
    W.atPt l '' (A ×ˢ Ioo 0 1) ⊆ (W.trace b)ᶜ := by
  rintro _ ⟨⟨u, t⟩, h, rfl⟩ mem
  have eq : u = b := (W.in_trace l u h.2).mp mem
  exact n (eq ▸ (show u ∈ A from h.1))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
