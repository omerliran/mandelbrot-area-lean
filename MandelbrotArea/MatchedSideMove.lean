module

public import MandelbrotArea.MatchedSideBasic

/-!
# Transport of aligned sides by compatible deck maps
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D : Layout Idx} {X : Side B} {Y : Side D} {ε : ℝ}
  {f g F G : ℂ → ℂ}

public theorem Aligned.move (h : Aligned F ε X Y) (a : MapsTo F disk disk)
    (u : ClosedDeck B.proj f) (v : ClosedDeck D.proj g) (e : EqOn (g ∘ F) (G ∘ f) disk) :
    Aligned G ε (X.move u) (Y.move v) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := u.map.bij.surjOn hz
  have eq : g (F x) = G (f x) := e hx
  rw [← eq,Y.move_height v (a hx),X.move_height u hx]
  exact h x hx

end MandelbrotArea.Periods.Renorm.Coverage.Surface
