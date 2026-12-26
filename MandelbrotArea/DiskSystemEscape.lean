module

public import MandelbrotArea.DiskSystemInitial
import MandelbrotArea.ReturnFrameDisk
import Mathlib.Tactic.Linarith

/-!
# Physical escape bounds for long weak returns
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {x z : ℂ}

private lemma escape_growth (h : ‖x‖ ≤ 4) (k : 4 ≤ ‖z‖) (j : ℕ) :
    4 + (j : ℝ) ≤ ‖(quad x)^[j] z‖ := by
  induction j with
  | zero => simpa using k
  | succ j ih =>
    have t := norm_sub_le (quad x ((quad x)^[j] z)) x
    rw [quad,add_sub_cancel_right,norm_pow] at t
    rw [iterate_succ_apply',quad,Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- The first iterate of every physical source point must remain below
the escape threshold if the return time exceeds the target bound. -/
public theorem physical_escape (b : Sizes) : ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} {x : ℂ}
    {ψ φ : ℂ → ℂ}, Weak b m n x ψ φ → ‖x‖ < 4 ∧
      physical m x '' (ψ '' disk) ⊆ ball (0:ℂ) 5 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b.T)] with m hm
  intro n x ψ φ h
  have small (z : ℂ) (hz : z ∈ physical m x '' (ψ '' disk)) : ‖quad x z‖ < 4 := by
    have bound : ‖(quad x)^[m+1] z‖ ≤ b.T := by
      obtain ⟨y,hy,eq⟩ := h.return_map.maps hz
      rw [← eq,physical,norm_div,div_le_iff₀ (norm_pos_iff.mpr h.base.ne)]
      exact h.original _ hy
    rw [iterate_succ_apply] at bound
    by_contra! k
    have j := (escape_growth h.param k m).trans bound
    linarith
  constructor
  · have zero : (0:ℂ) ∈ physical m x '' (ψ '' disk) :=
      ⟨ψ 0,mem_image_of_mem _ Charts.center_mem,by simp [physical,h.base.zero]⟩
    simpa [quad] using small 0 zero
  intro z hz
  have t := norm_sub_le (quad x z) x
  rw [quad,add_sub_cancel_right,norm_pow] at t
  apply mem_ball_zero_iff.mpr
  have j := small z hz
  rw [quad] at j
  nlinarith [h.param]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
