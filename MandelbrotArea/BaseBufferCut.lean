module

public import MandelbrotArea.BaseBufferBasic

/-!
# Additivity of outer length across a cut
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {V : Set ℝ}

public theorem cut_add (m : volume V ≠ ⊤) (a : ℝ) :
    volume.real (V ∩ Iic a) + volume.real (V ∩ Ici a) = volume.real V := by
  have h : volume.real (V ∩ Ioi a) = volume.real (V ∩ Ici a) :=
    measureReal_congr (ae_eq_set_inter .rfl Ioi_ae_eq_Ici)
  rw [← h, ← compl_Iic]
  exact measureReal_inter_add_sdiff measurableSet_Iic m

end MandelbrotArea.Periods.Renorm.Coverage.Surface
