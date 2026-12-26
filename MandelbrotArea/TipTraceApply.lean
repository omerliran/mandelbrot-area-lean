module

public import MandelbrotArea.TipTraceBasic

/-!
# Clearing a square while preserving its first tip track
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i k : Idx} {r : ℝ}
  {η ξ : C(I,ℂ)} {F : I × I → ℂ} {f : ℂ → ℂ}

public theorem TipSquare.apply_clear (t : TipSquare S.marksᶜ (S.pool i r) (S.pool k r) η ξ F)
    (h : TipClearance S (range F) (range η ∪ range ξ) r f) :
    ∃ G, ∃ u : TipSquare S.region (S.pool i r) (S.pool k r) η ξ G, Same S.marks t.track u.track := by
  have a (s : I) : F (0,s) ∈ range η ∪ range ξ := Or.inl ⟨s,(t.start s).symm⟩
  have b (s : I) : F (1,s) ∈ range η ∪ range ξ := Or.inr ⟨s,(t.finish s).symm⟩
  have u : TipSquare S.region (S.pool i r) (S.pool k r) η ξ (f ∘ F) :=
    ⟨h.cont.comp t.cont,fun s => (h.fixed (a s)).trans (t.start s),
      fun s => (h.fixed (b s)).trans (t.finish s),
      fun s => h.pool i (t.first s),fun s => h.pool k (t.last s),
      fun q => h.clear (mem_range_self q)⟩
  exact ⟨f ∘ F,u,h.same t.track u.track (fun s => mem_range_self (s,0))
    (a 0) (b 0) (fun _ => rfl)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
