module

public import MandelbrotArea.HullEntryBasic

/-!
# The lifted interior patch is preconnected and avoids the bottom
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {J : Set ℝ}
  {a b' r : ℝ} {W : Set ℂ} {x z : ℂ} {F G P : ℂ → ℂ} {n : ℕ}

public theorem Recovered.patch_away (h : Recovered x n P (E.physical J) G F)
    (b : W ⊆ E.retained J) (c : W ⊆ band 1)
    (v : Icc a b' ⊆ E.baseInterval) :
    Disjoint ((G ∘ E.start.chart) '' W) (E.foot G '' Icc a b') := by
  apply disjoint_left.mpr
  rintro _ ⟨w, hw, rfl⟩ ⟨s, hs, e⟩
  have p := Passage.retained_floor (v hs) J
  have eq := h.inj (mem_image_of_mem E.start.chart p)
    (mem_image_of_mem E.start.chart (b hw)) e
  have same := E.box_inj p.1 (b hw).1 eq
  exact (c hw).1.ne ((xy_im (s, 0)).symm.trans (congrArg Complex.im same))

public theorem Recovered.patch_connected (h : Recovered x n P (E.physical J) G F)
    (b : ball z r ∩ band 1 ⊆ E.retained J) :
    IsPreconnected ((G ∘ E.start.chart) '' (ball z r ∩ band 1)) :=
  ((convex_ball z r).inter (band_convex 1)).isPreconnected.image _ (h.box_cont.mono b)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
