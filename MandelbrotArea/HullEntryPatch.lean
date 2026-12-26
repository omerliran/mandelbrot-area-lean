module

public import MandelbrotArea.HullEntryBasic

/-!
# Relative neighborhoods at the lifted foot of a vertical
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {s : ℝ} {W Y : Set ℂ} {x : ℂ} {F G P : ℂ → ℂ} {n : ℕ}

public theorem Recovered.patch_near (h : Recovered x n P (E.physical J) G F)
    (s₀ : s ∈ E.baseInterval)
    (d : Reached S.region E.start.chart (band 1) (xy (s,0)))
    (m : W ∈ 𝓝 (E.foot G s)) (i : InjOn F W)
    (b : Y ∩ band 1 ⊆ E.retained J) (y : Y ∈ 𝓝 (xy (s,0)))
    (p : MapsTo (G ∘ E.start.chart) (Y ∩ band 1) W) :
    (G ∘ E.start.chart) '' (Y ∩ band 1) ∈ 𝓝[F ⁻¹' S.region] (E.foot G s) := by
  have r := Passage.retained_floor s₀ J
  have a : E.foot G s ∈ disk := h.lift.into (mem_image_of_mem _ r)
  have e : F (E.foot G s) = E.start.chart (xy (s,0)) := h.box_left r
  exact d.lifted e (h.sheet.analytic _ a).continuousAt i m y p (h.box_left.mono b)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
