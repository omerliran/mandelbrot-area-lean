module

public import MandelbrotArea.HalfCylinderBasic

/-!
# An exterior pole and uniqueness of ordered endpoints
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {A : Set ℂ} {L₀ R₀ L₁ R₁ : ℂ} {ε : ℝ} {u : ℂ → ℂ}

/-- The point of coordinate negative one lies outside the closed arc. -/
public theorem Oriented.pole (d : Oriented A L₀ R₀) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ b ∉ closure A := by
  let b := source L₀ R₀ ((-1:ℝ):ℂ)
  refine ⟨b, d.source_unit (-1), ?_⟩
  intro m
  have : (𝓝[A] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp m
  have h : 0 ≤ ((-1:ℝ):ℂ).im := le_of_eq (Complex.ofReal_im _).symm
  have c : ContinuousAt (target L₀ R₀) b := (d.target_reg (d.source_avoids h)).continuousAt
  have nonneg : 0 ≤ (target L₀ R₀ b).re := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
      (c.continuousWithinAt (s := A)).tendsto)
    filter_upwards [self_mem_nhdsWithin] with z i
    obtain ⟨t, pos, eq⟩ := d.axis_pos z i
    simpa only [comp_apply, eq, Complex.ofReal_re] using pos.le
  rw [show target L₀ R₀ b = ((-1:ℝ):ℂ) from d.back h, Complex.ofReal_re] at nonneg
  exact (neg_lt_zero.mpr one_pos).not_ge nonneg

public theorem Oriented.unique (d : Oriented (shore u) L₀ R₀) (a : Bank ε u)
    (e : Oriented (shore u) L₁ R₁) :
    L₀ = L₁ ∧ R₀ = R₁ := by
  obtain ⟨b, unit, out⟩ := d.pole
  exact a.ordered_unique d e unit out

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
