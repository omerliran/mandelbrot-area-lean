module

public import MandelbrotArea.ReturnStripBasic

/-!
# Approach of the lifted return strip to the full central piece
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {m : ℕ} {x : ℂ} {h : ℝ} {S : Layout (Fin (m+1))}
  {K : Set ℂ} {H g : ℂ → ℂ}

public theorem ReturnStrip.near (d : ReturnStrip S x K h H g) : Approaches g K := by
  intro V o sub
  have symm : K ⊆ V ∩ (Neg.neg ⁻¹' V) := by
    intro y hy
    refine ⟨sub hy, sub (show -y ∈ K from ?_)⟩
    rw [← d.pair.full]
    exact ⟨y, hy, by simp [quad]⟩
  have op : IsOpenMap (quad x) := iterate_open x 1
  have openSet := d.inv.reg.continuousOn.isOpen_inter_preimage
    ((S.stripEnd 0).domain d.pos d.small).1 (op _ (o.inter (o.preimage continuous_neg)))
  have inc : H '' S.island 0 ⊆ quad x '' (V ∩ (Neg.neg ⁻¹' V)) := by
    rw [(d.pair.sets d.inv).1]
    exact image_mono symm
  obtain ⟨δ, pos, near⟩ := S.approaches 0 _ openSet
    (fun _ j => ⟨.inl j, inc (mem_image_of_mem H j)⟩)
  refine ⟨min δ h, lt_min pos d.pos, ?_⟩
  intro z hz
  obtain ⟨y, hy, e⟩ := (near (band_thin (min_le_left _ _) hz)).2
  have eq := (d.agree z (band_thin (min_le_right _ _) hz)).trans e.symm
  rw [quad, quad, add_left_inj, sq_eq_sq_iff_eq_or_eq_neg] at eq
  rcases eq with eq | eq
  · exact eq.symm ▸ hy.1
  · rw [eq]
    exact hy.2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
