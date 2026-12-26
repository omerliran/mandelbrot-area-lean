module

public import MandelbrotArea.BoxStopBasic
import Mathlib.Tactic.Ring

/-!
# Total transverse mass equals the sum of the rectangle areas
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type}

public theorem Layout.total_mass (A : Layout Idx) [Fintype (Lane A)] :
    (∑ l : Lane A, volume.real l.rep.rectangle) = A.transverse (fun _ => True) := by
  simp only [Layout.transverse, and_true, ofPred_mem_eq]
  apply Finset.sum_congr rfl
  intro l _
  rw [Passage.rectangle_volume l.long, Passage.span_log, Passage.middle,
    Real.volume_real_Ioo, max_eq_left l.depth.le]
  ring

end MandelbrotArea.Periods.Renorm.Coverage.Surface
