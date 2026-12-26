module

public import MandelbrotArea.WindowLengthBasic
import Mathlib.Tactic.Ring

/-!
# Total buffered length over both orientations
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx}

public theorem Lane.piece_sum [Fintype Idx] (k : Lane S × Bool) :
    (∑ i, volume.real ((station k).piece i)) = k.1.rep.span - 2 := by
  rw [Finset.sum_eq_single_of_mem (station k).label (Finset.mem_univ _)]
  · rw [Entry.piece,ite_eq_left rfl,Passage.middle,Real.volume_real_Ioo_of_le (middle_pos k).le,
      ← station_span k,Passage.span_log]
    ring
  · intro i _ h
    simp [Entry.piece,h]

public theorem Lane.both [Fintype Idx] (S : Layout Idx) [Fintype (Lane S)] :
    (∑ i, ∑ k : Lane S × Bool, volume.real ((station k).piece i)) =
      2 * ∑ j : Lane S, (j.rep.span - 2) := by
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [piece_sum,Fintype.sum_bool,Finset.sum_add_distrib,two_mul]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
