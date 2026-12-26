module

public import MandelbrotArea.SeedStripBasic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Choosing a straight direction from the first derivative
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

/-- Normalize the inverse tangent direction. The rescaled divided
difference tends to the prescribed point of the target neighborhood. -/
public theorem straight_after_slope {f : ℂ → ℂ} {w z y : ℂ} {B : Set ℂ}
    (h : HasDerivAt f w z) (a : w ≠ 0) (e : f z = 0) (u : y ≠ 0) (b : B ∈ 𝓝 y) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ s : ℝ, s ∈ Ioc 0 1 ∧
      ∃ v ∈ B, f (z + d*(t:ℂ)) = (s:ℂ)*v := by
  let q := y / w
  have p : 0 < ‖q‖ := norm_pos_iff.mpr (div_ne_zero u a)
  let d := q / (‖q‖ : ℂ)
  refine ⟨d, ?_, ?_⟩
  · rw [show d = q / (‖q‖ : ℂ) from rfl, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos p, div_self p.ne']
  have c : Continuous (fun t : ℝ ↦ z + d*(t:ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have l : Tendsto (fun t : ℝ ↦ z + d*(t:ℂ)) (𝓝 0) (𝓝 z) := by
    simpa using c.tendsto 0
  have v : Tendsto (fun t : ℝ ↦ q * dslope f z (z + d*(t:ℂ))) (𝓝 0) (𝓝 y) := by
    have lim := (continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp l
    rw [dslope_same, h.deriv] at lim
    simpa only [q, div_mul_cancel₀ _ a, comp_apply] using lim.const_mul q
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds,
    (v.eventually b).filter_mono nhdsWithin_le_nhds] with t ht lt mem
  refine ⟨t / ‖q‖, ⟨div_pos ht p, (div_le_one p).mpr lt.le⟩, _, mem, ?_⟩
  rw [← sub_smul_dslope_of_zero e, smul_eq_mul, add_sub_cancel_left, Complex.ofReal_div]
  unfold d
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
