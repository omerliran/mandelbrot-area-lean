module

public import MandelbrotArea.RailSelectionBasic

/-!
# Intersections of open rails as pairs of real coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A : Layout Idx} {F H : ℂ → ℂ} {K K' : Set ℝ}

public theorem crossPairs_image {D : Set ℂ} {f : ℂ → ℂ}
    (q : ∀ z ∈ rowBand K, ∀ w ∈ rowBand K', F z = H w → z ∈ D ∧ f z = w) :
    crossPairs F H K K' ⊆ (fun z => (z.re, (f z).re)) '' D := by
  rintro ⟨a, b⟩ ⟨ha, hb, meet⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, eq⟩⟩ := not_disjoint_iff_nonempty_inter.mp meet
  have row {J : Set ℝ} {x y : ℝ} (u : x ∈ J) (v : y ∈ Ioo (0:ℝ) 1) :
      xy (x, y) ∈ rowBand J :=
    ⟨by simpa [band] using v, by simpa only [xy_re] using u⟩
  obtain ⟨inside, value⟩ := q _ (row ha hs) _ (row hb ht) eq.symm
  exact ⟨_, inside, by simp only [value, xy_re]⟩

public theorem openRail_rise (E : Passage A) (G : ℂ → ℂ) (s : ℝ) :
    openRail (G ∘ E.start.chart) s = E.rise G s '' Ioo (0:ℝ) 1 := rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
