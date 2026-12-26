module

public import MandelbrotArea.VerticalGapBasic

/-!
# Essentiality of a vertical capped in the primary disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {i k : Idx}
  {s : ℝ} {γ η ρ : C(I,ℂ)} {M : Set ℂ} {D : ℂ → Set ℂ}

public theorem Passage.essential_of_arc [Fintype Idx] (u : s ∈ E.baseInterval)
    (w : S.AtDisks M D)
    (v : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : CapJoin M (D (S.chart i 0)) (D (S.chart k 0))
      (S.chart i 0) (S.chart k 0) γ η ρ)
    (e : η = E.vertical s u) : ¬ Peripheral M c.path := by
  subst η
  have d := c.change w.marks.subset (w.islands i).subset (w.islands k).subset
  rw [c.same_path d,← w.marks]
  exact vertical_essential u v d

end MandelbrotArea.Periods.Renorm.Coverage.Surface
