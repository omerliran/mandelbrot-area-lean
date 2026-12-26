module

public import MandelbrotArea.SheetMatchBasic

/-!
# Aligning both pairs of low tips using a single lifted square
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y X' Y' : Side S} {r : ℝ}
  {η ξ v w : C(I,ℂ)} {F : I × I → ℂ}

public theorem TipSquare.align (a : LowTips X Y r v) (b : LowTips X' Y' r w)
    (p : ∀ t, η t = S.proj (v t)) (q : ∀ t, ξ t = S.proj (w t))
    (h : TipSquare S.region (S.pool i r) (S.pool k r) η ξ F) (u : r ≤ 1/2) :
    ∃ H g, ∃ d : ClosedDeck S.proj g, TipLift S F v H ∧
      (∀ t, H (1,t) = g (w t)) ∧ X'.move d = X ∧ Y'.move d = Y := by
  obtain ⟨H,l⟩ := h.lift a.inside p
  obtain ⟨g,d,e⟩ := l.finish b.inside (fun t => (h.finish t).trans (q t))
  exact ⟨H,g,d,l,e,l.ends h d e a b le_rfl u⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
