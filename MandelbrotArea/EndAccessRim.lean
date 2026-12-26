module

public import MandelbrotArea.EndAccessBasic

/-!
# Relative neighborhoods at the physical rim of a collar
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U : Set ℂ} {C : ℂ → ℂ} {R ε : ℝ} {z : ℂ}

public theorem Port.touch_region (d : Port U C R ε) (a : z ∈ axis) :
    Reached U (C ∘ wind) (band ε) z := by
  have m : wind z ∈ ball 0 R := mem_ball_zero_iff.mpr ((wind_unit a).trans_lt d.large)
  have c := d.analytic _ m
  have reg : AnalyticAt ℂ (C ∘ wind) z := c.comp (Surface.wind_reg z)
  refine ⟨closure_mono d.wind_into.image_subset
    (mem_closure_image reg.continuousAt (band_near d.thick a)), ?_⟩
  intro N h
  have n : deriv (C ∘ wind) z ≠ 0 := by
    rw [deriv_comp z c.differentiableAt (Surface.wind_reg z).differentiableAt]
    exact mul_ne_zero (d.inj.deriv_ne_zero isOpen_ball m c) (wind_simple z)
  have high : ∀ᶠ w in 𝓝 z, w.im < ε :=
    (isOpen_lt Complex.continuous_im continuous_const).eventually_mem
      ((show z.im = 0 from a).trans_lt d.thick)
  have cover : (C ∘ wind) '' (N ∩ {w : ℂ | w.im < ε}) ∈ 𝓝 ((C ∘ wind) z) := by
    rw [← reg.hasStrictDerivAt.map_nhds_eq n]
    exact image_mem_map (inter_mem h high)
  filter_upwards [mem_nhdsWithin_of_mem_nhds cover, self_mem_nhdsWithin] with y v i
  obtain ⟨w,⟨j,k⟩,rfl⟩ := v
  have p : 1 < ‖wind w‖ := lt_of_not_ge (fun e => d.missing _ e i)
  rw [wind_norm,Real.one_lt_exp_iff] at p
  exact ⟨w,⟨j,pos_of_mul_pos_right p (mul_pos zero_lt_two Real.pi_pos).le,k⟩,rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
