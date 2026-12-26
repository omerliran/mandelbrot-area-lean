module

public import MandelbrotArea.SeedStripBasic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# The planar seed chart and its escaping end
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M K : Set ℂ} {a₀ L : ℝ} {T₀ : ℂ ≃ₜ ℂ}

private def plane (T₀ : ℂ ≃ₜ ℂ) : (ℝ × ℝ) ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.symm.trans T₀

private lemma seed_plane (a₀ : ℝ) (T₀ : ℂ ≃ₜ ℂ) :
    seedMap a₀ T₀ = undoAt a₀ ∘ plane T₀ := by
  funext z
  change seedMap a₀ T₀ z = undoAt a₀ (T₀ (Complex.equivRealProdCLM.symm z))
  rw [Complex.equivRealProdCLM_symm_apply]
  rfl

private lemma Positioned.plane_zero (h : Positioned M K a₀ L T₀) :
    plane T₀ (L,0) = 0 := by
  change T₀ (Complex.equivRealProdCLM.symm (L,0)) = 0
  simpa only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_zero, zero_mul, add_zero]
    using h.pole

private lemma Positioned.plane_ne (h : Positioned M K a₀ L T₀) {z : ℝ × ℝ}
    (hz : z ≠ (L,0)) : plane T₀ z ≠ 0 :=
  fun e ↦ hz ((plane T₀).injective (e.trans h.plane_zero.symm))

public theorem Positioned.cont (h : Positioned M K a₀ L T₀) :
    ContinuousOn (seedMap a₀ T₀) {(L,0)}ᶜ := by
  rw [seed_plane]
  exact continuousOn_const.add
    ((plane T₀).continuous.continuousOn.inv₀ fun _ hz ↦ h.plane_ne hz)

private lemma band_ne_pole {z : ℝ × ℝ} (hz : z ∈ band L) : z ≠ (L,0) :=
  fun e ↦ hz.1.2.ne (congrArg Prod.fst e)

/-- Away from the pole, inversion followed by the inverse placement
gives a continuous inverse on the image of the open strip. -/
public theorem Positioned.region (h : Positioned M K a₀ L T₀)
    {W : Set (ℝ × ℝ)} (s : W ⊆ band L) (o : IsOpen W) :
    IsOpen (seedMap a₀ T₀ '' W) := by
  let back := (plane T₀).symm ∘ invertAt a₀
  have c : ContinuousOn back {(a₀ : ℂ)}ᶜ :=
    (plane T₀).symm.continuous.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz ↦ sub_ne_zero.mpr hz)
  have eq : seedMap a₀ T₀ '' W = {(a₀ : ℂ)}ᶜ ∩ back ⁻¹' W := by
    rw [seed_plane]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      constructor
      · change undoAt a₀ (plane T₀ z) ≠ (a₀ : ℂ)
        simpa [undoAt] using h.plane_ne (band_ne_pole (s hz))
      · simpa only [mem_preimage, back, comp_apply, invert_undo, Homeomorph.symm_apply_apply]
          using hz
    · rintro ⟨_, hy⟩
      exact ⟨back y, hy, by simp only [back, comp_apply, Homeomorph.apply_symm_apply, undo_invert]⟩
  rw [eq]
  exact c.isOpen_inter_preimage isClosed_singleton.isOpen_compl o

/-- The terminal end approaches the inversion pole through nonzero values. -/
public theorem Positioned.escape (h : Positioned M K a₀ L T₀) :
    Tendsto (fun z => ‖seedMap a₀ T₀ z‖) (𝓝[band L] (L,0)) atTop := by
  have t : Tendsto (plane T₀) (𝓝[band L] (L,0)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((h.plane_zero ▸ (plane T₀).continuous.tendsto (L,0)) :
        Tendsto (plane T₀) (𝓝 (L,0)) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact h.plane_ne (band_ne_pole hz)
  rw [seed_plane]
  exact tendsto_norm_cobounded_atTop.comp
    ((tendsto_const_add_cobounded (a₀ : ℂ)).comp (tendsto_inv₀_nhdsNE_zero.comp t))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
