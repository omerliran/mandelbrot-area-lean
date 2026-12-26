module

public import MandelbrotArea.SheetCountBasic

/-!
# Enlarging the cutoff and changing the lift of an accessible end
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Z : Side S} {r s : ℝ}
  {a : ℂ} {G Q g : ℂ → ℂ}

public theorem FromMark.mono (h : FromMark Q G X r a) (p : r ≤ s) :
    FromMark Q G X s a := by
  obtain ⟨i,z,γ,l,m,k,e⟩ := h.cap
  exact ⟨h.sheet,h.mark,i,z,γ,l,X.lowBand_mono p m,
    ⟨k.start,fun t => S.pool_mono i p (k.inside t),k.miss⟩,e⟩

public theorem sheetSet_mono (Q : ℂ → ℂ) (X : Side S) (a : ℂ) (p : r ≤ s) :
    sheetSet Q X r a ⊆ sheetSet Q X s a := by
  rintro _ ⟨G,h,rfl⟩
  exact (h.mono p).mem

public theorem FromMark.predeck (h : FromMark Q G X r a) (d : ClosedDeck S.proj g)
    (e : Z.move d = X) : FromMark Q (G ∘ g) Z r a := by
  subst X
  obtain ⟨i,z,γ,l,m,k,t⟩ := h.cap
  obtain ⟨f,c,u⟩ := d.inverse
  have label := l.move c
  have height := (Z.move d).move_height c m.1
  rw [Z.back d c u.1] at label height
  refine ⟨h.sheet.predeck d,h.mark,i,f z,γ,label,
    ⟨c.map.bij.mapsTo m.1,height.trans_lt m.2⟩,k,?_⟩
  rw [comp_apply,u.2 (ball_subset_closedBall m.1)]
  exact t

end MandelbrotArea.Periods.Renorm.Coverage.Surface
