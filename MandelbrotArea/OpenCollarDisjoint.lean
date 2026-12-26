module

public import MandelbrotArea.OpenCollarBasic

/-!
# Disjoint neighborhoods of the physical ends

The lower half-cylinders are disjoint and lie in the exterior.
Shrinking any one of them also avoids a prescribed compact trace
in that exterior.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {r : ℝ} {L : Set ℂ}

public theorem Layout.pool_disjoint (S : Layout Idx)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (v : r ≤ 1/2) :
    Pairwise (fun i j => Disjoint (S.pool i r) (S.pool j r)) := by
  intro i j ne
  have d : Disjoint (S.island i ∪ S.lower i) (S.island j ∪ S.lower j) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨a ne,(S.misses i).mono_right (S.lower_in j)⟩,
       disjoint_union_right.mpr ⟨(S.misses j).symm.mono_left (S.lower_in i),S.separate ne⟩⟩
  exact d.mono (S.pool_mono i v) (S.pool_mono j v)

public theorem Layout.pool_small (S : Layout Idx) (i : Idx) (p : 0 < r)
    (l : IsCompact L) (v : L ⊆ S.region) : ∃ t > 0, t < r ∧ Disjoint (S.pool i t) L := by
  have k : S.island i ⊆ Lᶜ := fun _ h => disjoint_left.mp ((S.misses i).mono_right v) h
  obtain ⟨δ,d,m⟩ := S.approaches i _ l.isClosed.isOpen_compl k
  obtain ⟨t,q,b⟩ := exists_between (lt_min p d)
  have sub : S.pool i t ⊆ Lᶜ :=
    union_subset k ((image_mono (band_thin (lt_min_iff.mp b).2.le)).trans m.image_subset)
  exact ⟨t,q,(lt_min_iff.mp b).1,disjoint_left.mpr (fun _ h => sub h)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
