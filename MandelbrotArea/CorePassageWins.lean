module

public import MandelbrotArea.CorePassageMove

/-!
# Equivariance and uniqueness of the side of strictly largest rank
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {g : ℂ → ℂ} {z : ℂ}

public theorem Side.move_wins (d : ClosedDeck S.proj g) (m : z ∈ disk)
    (a : X.wins z) : (X.move d).wins (g z) := by
  intro Y ne
  obtain ⟨f,k,h⟩ := d.inverse
  have e := Y.back k d h.2
  rw [← e,move_rank _ d m,move_rank _ d m]
  apply a
  intro j
  apply ne
  rw [← e,arc_ext j]

public theorem Side.win_unique (a : X.wins z) (b : Y.wins z) : X = Y := by
  apply arc_ext
  by_contra ne
  exact (a Y (Ne.symm ne)).not_ge (b X ne).le

end MandelbrotArea.Periods.Renorm.Coverage.Surface
