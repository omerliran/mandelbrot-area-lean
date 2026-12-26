module

public import MandelbrotArea.BaseBufferBasic

/-!
# Openness and the two separated buffers of a base point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {V : Set ℝ} {s : ℝ}

public theorem bufferedBase_open (V : Set ℝ) : IsOpen (bufferedBase V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨a, b, ha, hb, left, right⟩
  exact mem_of_superset (Ioo_mem_nhds ha hb) fun _ h => ⟨a, b, h.1, h.2, left, right⟩

public theorem bufferedBase_extract (p : s ∈ bufferedBase V) :
    ∃ U ⊆ V, ∃ W ⊆ V, U ⊆ Iio s ∧ W ⊆ Ioi s ∧
      volume.real U = 10 ∧ volume.real W = 10 := by
  obtain ⟨a, b, ha, hb, left, right⟩ := p
  exact ⟨V ∩ Iic a, inter_subset_left, V ∩ Ici b, inter_subset_left,
    fun _ h => lt_of_le_of_lt h.2 ha, fun _ h => hb.trans_le h.2, left, right⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
