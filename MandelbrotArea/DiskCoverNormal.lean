module

public import MandelbrotArea.DiskCoverBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded coordinates from an omitted ball
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U : Set ℂ} {x : ℂ}

/-- Invert about the center of an omitted ball, then translate the base point to zero. -/
public theorem bounded_coordinate (x₀ : x ∈ U) (b : (interior Uᶜ).Nonempty) :
    ∃ φ : ℂ → ℂ, AnalyticOnNhd ℂ φ U ∧ InjOn φ U ∧ MapsTo φ U disk ∧ φ x = 0 := by
  obtain ⟨a, ha⟩ := b
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  have sep {z : ℂ} (hz : z ∈ U) : r ≤ ‖z - a‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt (fun h ↦ hu (mem_ball.mpr h) hz)
  have avoid {z : ℂ} (hz : z ∈ U) : z - a ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (sep hz))
  let c : ℂ := ((r / 4 : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have bound {z : ℂ} (hz : z ∈ U) : ‖c / (z - a)‖ ≤ 1 / 4 := by
    rw [norm_div, div_le_iff₀ (hr.trans_le (sep hz))]
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [sep hz]
  refine ⟨fun z ↦ c / (z - a) - c / (x - a), ?_, ?_, ?_, sub_self _⟩
  · intro z hz
    exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (avoid hz)).sub
      analyticAt_const
  · intro z hz w hw h
    have e := (div_eq_div_iff (avoid hz) (avoid hw)).mp (sub_left_inj.mp h)
    exact sub_left_inj.mp (mul_left_cancel₀ hc e.symm)
  · intro z hz
    apply mem_ball_zero_iff.mpr
    exact (norm_sub_le _ _).trans_lt (by linarith [bound hz, bound x₀])

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
