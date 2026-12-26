module

public import MandelbrotArea.BufferedPatchBasic

/-!
# Strip coordinates for a buffered lane patch
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {x : ℂ} {n h : ℕ}
  {U T : Set ℂ} {P : ℂ → ℂ}

public theorem BufferedLane.patch_image (d : BufferedLane A B x n U P h T) :
    d.patch = d.E.start.chart '' d.positions := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, bs, t, ht, avoid, rfl⟩
    refine ⟨xy (s,t), ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
    · simpa [band] using ht
    · simpa only [xy_re] using hs
    · simpa only [xy_re] using bs
    · simpa only [xy_re, xy_im] using avoid
  · rintro _ ⟨z, ⟨⟨hz, hs⟩, bs, avoid⟩, rfl⟩
    refine ⟨z.re, hs, bs, z.im, hz, avoid, ?_⟩
    exact congrArg d.E.start.chart (Complex.ext (xy_re _) (xy_im _))

public theorem BufferedLane.positions_in (d : BufferedLane A B x n U P h T) :
    d.positions ⊆ d.E.retained d.base :=
  fun _ hz => Passage.rowBand_sub d.data.sub (Subset.refl _) hz.1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
