module

public import MandelbrotArea.WideBandBasic

/-!
# Deck transformations preserve the top pair of ranks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {g : ℂ → ℂ} {z : ℂ}

public theorem Passage.top_move (d : ClosedDeck S.proj g) (h : z ∈ disk)
    (a : F.start = E.start.move d) (b : F.finish = E.finish.move d) (u : E.top z) :
    F.top (g z) := by
  intro Y i j
  obtain ⟨f,k,v⟩ := d.inverse
  have e := Y.back k d v.2
  rw [← e,a,b,Side.move_rank _ d h,Side.move_rank _ d h,Side.move_rank _ d h]
  exact u (Y.move k) (fun p => i (by rw [← e,p,a])) (fun p => j (by rw [← e,p,b]))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
