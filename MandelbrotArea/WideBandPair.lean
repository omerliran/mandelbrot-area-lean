module

public import MandelbrotArea.WideBandBasic

/-!
# Uniqueness of the unordered pair of highest ranked sides
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {z : ℂ}

private theorem top_start (a : E.top z) (b : F.top z) :
    E.start = F.start ∨ E.start = F.finish := by
  by_contra e
  obtain ⟨p,q⟩ := not_or.mp e
  have h := b E.start p q
  by_cases f : F.start = E.finish
  · have k : F.finish ≠ E.finish := fun j ↦ F.sides_ne (f.trans j.symm)
    exact (a F.finish (Ne.symm q) k).1.not_ge h.2.le
  · exact (a F.start (Ne.symm p) f).1.not_ge h.1.le

/-- Only comparisons with outside sides are needed, so the two ranks may tie. -/
public theorem Passage.top_pair (a : E.top z) (b : F.top z) :
    (E.start = F.start ∧ E.finish = F.finish) ∨
      (E.start = F.finish ∧ E.finish = F.start) := by
  have c : E.flip.top z := fun Y i j ↦ (a Y j i).symm
  have t : E.finish = F.start ∨ E.finish = F.finish := top_start c b
  rcases top_start a b with u | u
  · exact .inl ⟨u,t.resolve_left (fun v ↦ E.sides_ne (u.trans v.symm))⟩
  · exact .inr ⟨u,t.resolve_right (fun v ↦ E.sides_ne (u.trans v.symm))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
