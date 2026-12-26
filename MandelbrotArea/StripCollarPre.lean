module

public import MandelbrotArea.StripCollarBasic

/-!
# Pulling a thin strip back to the physical collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {P u g : ℂ → ℂ} {L₀ R₀ : ℂ} {ε δ k : ℝ}

public theorem Circuit.pre_repeats (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u) (δ : ℝ) :
    Repeats 1 (band ε ∩ adjust L₀ R₀ u ⁻¹' band δ) := by
  intro z
  rw [Complex.ofReal_one, mem_inter_iff, mem_inter_iff, band_step]
  apply and_congr_right
  intro i
  rw [mem_preimage, mem_preimage, adjust, comp_apply, comp_apply, d.upper_step a i, band_shift]

public theorem Circuit.pre_local (d : Circuit P u ε L₀ R₀ k g) (a : Bank ε u)
    (b₀ : 0 < δ) (x : ℂ) (i : x ∈ axis) :
    ∀ᶠ z in 𝓝 x, 0 < z.im → z ∈ band ε ∩ adjust L₀ R₀ u ⁻¹' band δ := by
  have m : u x ∈ shore u := mem_image_of_mem _ i
  have c : ContinuousAt (adjust L₀ R₀ u) x :=
    ((d.ordered.axis_reg _ m).comp (a.regular _ i)).continuousAt
  have h : x.im < ε := (show x.im = 0 from i).trans_lt a.pos
  have j : (adjust L₀ R₀ u x).im < δ :=
    (show (adjust L₀ R₀ u x).im = 0 from d.ordered.to_axis m).trans_lt b₀
  filter_upwards [(Complex.continuous_im.tendsto x).eventually_lt_const h,
    ((Complex.continuous_im.tendsto _).comp c).eventually_lt_const j] with z e f p
  have b : z ∈ band ε := ⟨p, e⟩
  exact ⟨b, (d.ordered.to_band (a.inside b)).1, f⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
