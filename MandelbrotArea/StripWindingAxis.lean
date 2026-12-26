module

public import MandelbrotArea.StripWindingBasic
import MandelbrotArea.StripCollarCompact

/-!
# A principal logarithm for the derivative over a low period
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {P C u g : ℂ → ℂ} {L₀ R₀ z : ℂ} {R ε k : ℝ}

public theorem Circuit.axis_slit (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : Port U C R ε) (h : EndLift P C ε u) (i : z ∈ axis) :
    ∀ᶠ w in 𝓝 z, deriv (adjust L₀ R₀ u) w ∈ Complex.slitPlane := by
  have m : u z ∈ shore u := mem_image_of_mem _ i
  have f : AnalyticAt ℂ (adjust L₀ R₀ u) z :=
    (d.ordered.axis_reg _ m).comp (h.regular _ i)
  have j : adjust L₀ R₀ u z ∈ axis := d.ordered.to_axis m
  have sign := upper_sign h.pos f i j (fun _ q => (d.adjust_in h.toBank q).1)
  have n : deriv (adjust L₀ R₀ u) z ≠ 0 := by
    have r := d.ordered.avoids m
    obtain ⟨t, pos, v⟩ := d.ordered.axis_pos _ m
    have b : target L₀ R₀ (u z) ≠ 0 := v.symm ▸ Complex.ofReal_ne_zero.mpr pos.ne'
    have eq : unchannel L₀ R₀ ∘ adjust L₀ R₀ u =ᶠ[𝓝 z] u := by
      filter_upwards [(h.regular _ i).continuousAt.eventually_ne r,
        ((d.ordered.target_reg r).comp (h.regular _ i)).continuousAt.eventually_ne b]
        with w hr hb
      exact d.ordered.undo_level hr hb
    have e := eq.deriv_eq
    rw [deriv_comp _ (d.ordered.reverse_axis_reg _ j).differentiableAt f.differentiableAt] at e
    intro zero
    rw [zero, mul_zero] at e
    exact h.axis_deriv a p₀ i e.symm
  apply f.deriv.continuousAt.eventually
  apply Complex.isOpen_slitPlane.eventually_mem
  rcases sign.eq_or_lt with e | e
  · exact Complex.mem_slitPlane_iff.mpr (.inr fun b => n (Complex.ext e.symm b))
  exact Complex.mem_slitPlane_iff.mpr (.inl e)

public theorem Circuit.low_slit (d : Circuit P u ε L₀ R₀ k g)
    (p₀ : Projection U P) (a : Port U C R ε) (h : EndLift P C ε u) :
    ∃ s ∈ Ioo 0 ε, ∀ t ∈ Icc (0:ℝ) 1,
      deriv (adjust L₀ R₀ u) (hline s t) ∈ Complex.slitPlane := by
  obtain ⟨η, pos, sub⟩ := compact_base
    (V := deriv (adjust L₀ R₀ u) ⁻¹' Complex.slitPlane)
    (fun _ i => (d.axis_slit p₀ a h i).mono fun _ q _ => q) 1
  obtain ⟨s, l, r⟩ := exists_between (lt_min a.thick pos)
  exact ⟨s, ⟨l, (lt_min_iff.mp r).1⟩, fun t it => sub t it s ⟨l, (lt_min_iff.mp r).2⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
