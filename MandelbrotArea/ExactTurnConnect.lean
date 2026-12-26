module

public import MandelbrotArea.ExactTurnBasic

/-!
# A connected band covered by equal or disjoint translates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {U : Set ℂ} {t q : ℝ}

public theorem in_one_slide (o : IsOpen U) (a : 0 < t)
    (c : ∀ z ∈ band t, ∃ k, z ∈ slide U q k)
    (d : ∀ k, slide U q k = U ∨ Disjoint U (slide U q k)) :
    band t ⊆ U := by
  have b := band_connected a
  refine b.isPreconnected.subset_of_closure_inter_subset o ?_ ?_
  · obtain ⟨z, hz⟩ := b.nonempty
    obtain ⟨k, hk⟩ := c z hz
    exact ⟨_, band_translate hz k q, hk⟩
  · rintro z ⟨hz, h⟩
    obtain ⟨k, hk⟩ := c z h
    rcases d k with e | j
    · exact e ▸ hk
    obtain ⟨w, hw, hu⟩ := mem_closure_iff.mp hz _ (slide_open o q k) hk
    exact (disjoint_left.mp j hu hw).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
