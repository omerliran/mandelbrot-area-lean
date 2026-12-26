module

public import MandelbrotArea.MatchedSideBasic

/-!
# Physical labels and the middle band on any lifted side
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {α : Idx → ℝ} {ε : ℝ} {g : ℂ → ℂ} {z : ℂ}

public theorem Side.atLabel.move {Z : Side S} (h : Z.atLabel i) (d : ClosedDeck S.proj g) :
    (Z.move d).atLabel i := by
  obtain ⟨f,b,e⟩ := h
  obtain ⟨u,c,q⟩ := d.inverse
  refine ⟨f ∘ u,b.comp c,?_⟩
  rw [image_comp]
  change f '' ((Z.move d).move c).arc = (S.side i).arc
  rwa [Z.back d c q.1]

public theorem Side.atLabel.unique {Z : Side S} (h : Z.atLabel i) (k : Z.atLabel j) : i = j := by
  obtain ⟨f,b,e⟩ := h
  have v := k.move b
  rw [show Z.move b = S.side i from Side.arc_ext e] at v
  obtain ⟨u,d,q⟩ := v
  exact Layout.label d q

public theorem ThinEnds.over_middle (h : ThinEnds B D α ε) (Y : Side D)
    (m : z ∈ disk) (l : ε ≤ (Y.place z).im) (u : (Y.place z).im ≤ 1-ε) :
    D.proj z ∈ B.region := by
  obtain ⟨i,f,d,e⟩ := Y.canonical
  have eq := Y.move_height d m
  rw [show Y.move d = D.side i from Side.arc_ext e] at eq
  rw [← eq] at l u
  have w := h.middle i ((h.le i).trans l) u
  have back : (D.side i).lift ((D.side i).place (f z)) = f z :=
    (D.side i).orient.inverse.1 (d.map.bij.mapsTo m)
  have v : (D.side i).chart ((D.side i).place (f z)) ∈ B.region := w.2
  rwa [(D.side i).cover w.1,back,d.over _ m] at v

end MandelbrotArea.Periods.Renorm.Coverage.Surface
