module

public import MandelbrotArea.TracePairBasic

/-!
# Containment of stopped rails in the full verticals
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A : Layout Idx} {α β u v : ℝ}

public theorem Passage.short_subset (E : Passage A) (G : ℂ → ℂ) (α β u v : ℝ) :
    E.shortRails G α β u v ⊆ E.rails G α β u v :=
  union_subset_union (image_mono Ico_subset_Icc_self) (image_mono Ico_subset_Icc_self)

public theorem Passage.rails_full (E : Passage A) (G : ℂ → ℂ)
    (p : u ≤ 1) (q : v ≤ 1) :
    E.rails G α β u v ⊆ E.rise G α '' Icc 0 1 ∪ E.rise G β '' Icc 0 1 :=
  union_subset_union (image_mono (Icc_subset_Icc le_rfl p))
    (image_mono (Icc_subset_Icc le_rfl q))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
