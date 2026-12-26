module

public import MandelbrotArea.ByEndsBasic

/-!
# Deck invariance of the marked class of a pair of ends
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {g : ℂ → ℂ} {τ : C(I,ℂ)}

public theorem AtSides.move (h : AtSides X Y r τ) (d : ClosedDeck S.proj g) :
    AtSides (X.move d) (Y.move d) r τ := by
  have low (Z : Side S) : MapsTo g (Z.lowBand r) ((Z.move d).lowBand r) := by
    intro z m
    exact ⟨d.map.bij.mapsTo m.1,(Z.move_height d m.1).trans_lt m.2⟩
  obtain ⟨i,j,l,m,k⟩ := h
  exact ⟨i,j,l.move d,m.move d,k.change (Subset.refl _) (Subset.refl _)
    d.map.analytic.continuousOn d.map.bij.mapsTo (low X) (low Y) (fun z a => d.over z a)⟩

public theorem ByEnds.move (h : ByEnds X Y τ) (d : ClosedDeck S.proj g) :
    ByEnds (X.move d) (Y.move d) τ := by
  obtain ⟨r,p,q,k⟩ := h
  exact (k.move d).byEnds p q

private theorem carry_ends {R T : Passage S} (h : R.related T)
    (k : ByEnds R.start R.finish τ) : ByEnds T.start T.finish τ := by
  obtain ⟨g,d,l,m⟩ := h
  rw [← show R.start.move d = T.start from Side.arc_ext l,
    ← show R.finish.move d = T.finish from Side.arc_ext m]
  exact k.move d

public theorem Passage.related.ends {R T : Passage S} (h : R.related T) :
    ByEnds R.start R.finish τ ↔ ByEnds T.start T.finish τ :=
  ⟨carry_ends h,carry_ends h.symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
