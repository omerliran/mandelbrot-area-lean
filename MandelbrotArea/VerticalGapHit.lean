module

public import MandelbrotArea.VerticalGapBasic

/-!
# A vertical between primary disks gives the full gap on the leaf
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {i k : Idx}
  {a b : ℂ} {s : ℝ} {D : ℂ → Set ℂ} {M : Set ℂ}

public theorem Passage.primary_gap (u : s ∈ E.baseInterval)
    (w : S.AtDisks M D) (l : E.leaf s 0 ∈ S.island i) (r : E.leaf s 1 ∈ S.island k) :
    DiskGap M D (E.leaf s) 0 1 (S.chart i 0) (S.chart k 0) := by
  refine ⟨⟨left_mem_Icc.mpr zero_le_one, w.center i, by rwa [w.islands]⟩,
    ⟨right_mem_Icc.mpr zero_le_one, w.center k, by rwa [w.islands]⟩, zero_lt_one, ?_⟩
  intro t ht z hz
  rw [← w.marks] at hz
  obtain ⟨j, rfl⟩ := hz
  rw [w.islands]
  exact disjoint_right.mp (S.misses j) (leaf_inside u ht)

public theorem Passage.vertical_arc (u : s ∈ E.baseInterval)
    (g : DiskGap M D (E.leaf s) 0 1 a b) :
    g.arc (Passage.leaf_cont u) = E.vertical s u := by
  apply ContinuousMap.ext
  intro t
  change E.leaf s (leafTime 0 1 t) = E.leaf s t.val
  simp [leafTime]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
