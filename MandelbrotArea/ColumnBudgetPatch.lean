module

public import MandelbrotArea.ColumnBudgetBasic

/-!
# Projected columns are disjoint core patches for inequivalent passages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E F : Passage S}

public theorem Passage.column_in (E : Passage S) : column E.near E.far ⊆ band 1 :=
  fun _ m => (E.column_select m).1

public theorem Passage.column_inj (E : Passage S) : InjOn E.start.chart (column E.near E.far) :=
  E.injective.mono (fun _ m => E.column_select m)

public theorem Passage.patch_in (E : Passage S) : E.patch ⊆ S.core := by
  rintro _ ⟨z,m,rfl⟩
  exact Passage.in_core (E.column_select m)

public theorem Passage.patch_disjoint (e : ¬ E.related F) : Disjoint E.patch F.patch :=
  (Passage.apart e).mono (image_mono (fun _ m => E.column_select m))
    (image_mono (fun _ m => F.column_select m))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
