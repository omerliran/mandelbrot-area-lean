module

public import MandelbrotArea.CorePassageBasic

/-!
# Trivial stabilizers of unordered pairs of lifted ends
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {g : ℂ → ℂ}

public theorem Passage.free (E : Passage S) (d : ClosedDeck S.proj g)
    (h : (g '' E.start.arc = E.start.arc ∧ g '' E.finish.arc = E.finish.arc) ∨
      (g '' E.start.arc = E.finish.arc ∧ g '' E.finish.arc = E.start.arc)) :
    EqOn g id (closedBall (0:ℂ) 1) := by
  obtain ⟨i,u,a,r⟩ := E.start.ideal
  obtain ⟨j,v,b,s⟩ := E.finish.ideal
  have x := E.start.orient
  have y := E.finish.orient
  have q := E.start.apart E.finish E.different
  rw [r] at x
  rw [s] at y
  rw [r,s] at q h
  exact d.pair_free S.cover S.domain a.toBank b.toBank x y q h

/-- Reversing a passage gives a distinct ordered deck class. -/
public theorem Passage.no_flip (E : Passage S) : ¬ E.related E.flip := by
  rintro ⟨g,d,h,k⟩
  have e := E.free d (.inr ⟨h,k⟩)
  have m : g '' E.start.arc = E.start.arc :=
    (image_congr (e.mono E.start.bound)).trans (image_id _)
  exact E.different (m.symm.trans h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
