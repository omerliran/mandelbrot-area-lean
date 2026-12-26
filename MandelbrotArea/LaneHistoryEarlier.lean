module

public import MandelbrotArea.LaneHistoryBasic

/-!
# Recovering a path from an earlier use of its unoriented lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {γ : C(I,ℂ)} {A : ℕ → Set C(I,ℂ)} {n : ℕ}

public theorem Layout.earlier (e : γ ∈ S.carried (S.usedThrough A n))
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    ∃ j ≤ n, ∃ η ∈ A j, Same S.marks γ η ∨ Same S.marks γ (backPath η) := by
  obtain ⟨⟨l,b⟩,⟨j,h,η,t,v,w⟩,g⟩ := e
  refine ⟨j,h,η,t,?_⟩
  change Lane.carries (l,v) η at w
  have same {ξ : C(I,ℂ)} (k : Lane.carries (l,b) ξ) : Same S.marks γ ξ :=
    ByEnds.unique g k d
  have orient : (l,b) = (l,v) ∨ (l,b) = Lane.opposite (l,v) := by
    cases b <;> cases v <;> simp [Lane.opposite]
  rcases orient with h₁ | h₂
  · left
    apply same
    rwa [h₁]
  · right
    apply same
    rw [h₂]
    exact Lane.carries_reverse w

end MandelbrotArea.Periods.Renorm.Coverage.Surface
