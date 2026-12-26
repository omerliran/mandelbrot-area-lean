module

public import MandelbrotArea.WindowLengthBasic

/-!
# Disjoint buffered intervals in a chosen period window
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx}

public theorem Entry.piece_open (A : Entry S) (i : Idx) : IsOpen (A.piece i) := by
  unfold piece
  split
  · exact isOpen_Ioo
  · exact isOpen_empty

private lemma Entry.piece_base {A : Entry S} {i : Idx} {x : ℝ} (m : x ∈ A.piece i) :
    i = A.label ∧ x ∈ A.route.base := by
  unfold piece at m
  split at m
  · exact ⟨by assumption, A.route.middle_sub m⟩
  · exact (notMem_empty x m).elim

public theorem Entry.piece_in (A : Entry S) (i : Idx) :
    A.piece i ⊆ S.frame i (S.seam i) := by
  intro x m
  obtain ⟨rfl,j⟩ := piece_base m
  exact A.contained j

public theorem Lane.pieces_apart (S : Layout Idx) (i : Idx) :
    Pairwise fun a b : Lane S × Bool =>
      Disjoint ((station a).piece i) ((station b).piece i) := by
  intro a b d
  apply disjoint_left.mpr
  intro x m n
  obtain ⟨u,p⟩ := Entry.piece_base m
  obtain ⟨v,q⟩ := Entry.piece_base n
  have e : (station a).route.start = (station b).route.start := by
    rw [(station a).anchored, (station b).anchored, ← u, ← v]
  rcases Passage.order e (station_sep d) with h | h
  · exact p.2.not_ge (h.trans q.1.le)
  · exact q.2.not_ge (h.trans p.1.le)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
