module

public import MandelbrotArea.CoverMetricBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Decay of the covering density at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U : Set ℂ} {z : ℂ} {r : ℝ} {P : ℂ → ℂ}

/-- Test the density on the affine disk of radius half the distance to zero. -/
public theorem outside_test (d : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f disk → MapsTo f disk U →
    density P (f 0) * ‖deriv f 0‖ ≤ 2) (s : Uᶜ ⊆ ball (0:ℂ) r)
    (i : 0 < ‖z‖) (j : 2*r ≤ ‖z‖) : density P z ≤ 4 / ‖z‖ := by
  let f : ℂ → ℂ := fun w ↦ z + z / 2 * w
  have a : AnalyticOnNhd ℂ f disk :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have m : MapsTo f disk U := by
    intro w hw
    by_contra b
    have q := mem_ball_zero_iff.mp (s b)
    have h := norm_sub_le (f w) (z / 2 * w)
    rw [show f w - z / 2 * w = z from add_sub_cancel_right _ _,
      norm_mul, norm_div, Complex.norm_two] at h
    have l := mul_lt_of_lt_one_right (half_pos i) (mem_ball_zero_iff.mp hw)
    linarith only [q,h,l,j]
  have e : deriv f 0 = z / 2 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (z / 2)).const_add z).deriv
  have h := d f a m
  rw [e, show f 0 = z by simp [f], norm_div, Complex.norm_two] at h
  apply (le_div_iff₀ i).mpr
  linarith only [h]

/-- Any positive exponential threshold eventually bounds the density strictly. -/
public theorem outside_exp (d : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f disk → MapsTo f disk U →
    density P (f 0) * ‖deriv f 0‖ ≤ 2) (k : IsCompact Uᶜ) :
    ∀ t : ℝ, ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → z ∈ U ∧ density P z < Real.exp t := by
  intro t
  obtain ⟨r,l,s⟩ := k.isBounded.subset_ball_lt (4 / Real.exp t) (0:ℂ)
  have p := Real.exp_pos t
  have b : 0 < r := lt_trans (div_pos (by norm_num) p) l
  refine ⟨2*r, by linarith only [b], fun z hz ↦ ?_⟩
  have h : r < ‖z‖ := by linarith only [b,hz]
  have i := b.trans h
  constructor
  · by_contra a
    exact h.not_ge (mem_ball_zero_iff.mp (s a)).le
  · apply lt_of_le_of_lt (outside_test d s i hz)
    rw [div_lt_iff₀ i, mul_comm]
    exact (div_lt_iff₀ p).mp (l.trans h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
