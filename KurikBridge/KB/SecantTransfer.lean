module

public import KB.SecantMotion

/-!
# Transferring a normalized estimate to an ordinary secant

Each forward difference is compared to the matching backward
difference at the two parameters. The change of the short reference
is small by Schwarz. Only the quotient of backward differences uses
the logarithmic distortion estimate.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem ratio_close_iff {a b : ℂ} {r : ℝ} (hb : b ≠ 0) :
    ‖a/b - 1‖ ≤ r ↔ dist a b ≤ r * ‖b‖ := by
  rw [div_sub_one hb, norm_div, div_le_iff₀ (norm_pos_iff.mpr hb), dist_eq_norm]

theorem ratio_error_product {a b : ℂ} (ha : ‖a - 1‖ ≤ 1/16) (hb : ‖b - 1‖ ≤ 1/16) :
    ‖a*b - 1‖ ≤ 1/6 := by
  have hbn : ‖b‖ ≤ 17/16 := by
    have h := norm_add_le (b-1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith only [h, hb]
  rw [show a*b-1 = (a-1)*b + (b-1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith only [mul_le_mul ha hbn (norm_nonneg _) (by norm_num), hb]

theorem secant_transfer {x₀ x₁ p₀ p₁ y₀ y₁ q₀ q₁ : ℂ}
    (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (hq : q₀ ≠ 0) (hq' : q₁ ≠ 0)
    (h₀ : dist x₀ y₀ ≤ ‖x₀‖/64) (h₁ : dist x₁ y₁ ≤ ‖x₀‖/64)
    (hr₀ : dist p₀ q₀ ≤ ‖p₀‖/64) (hr₁ : dist p₁ q₁ ≤ ‖p₀‖/64)
    (href : dist p₁ p₀ ≤ 1/64 * ‖p₀‖)
    (hvar : ‖(y₁/q₁)/(y₀/q₀) - 1‖ ≤ 1/16) : ‖x₁/x₀ - 1‖ < 1/4 := by
  have hq₂ : ‖q₁/q₀ - 1‖ ≤ 1/16 := by
    rw [ratio_close_iff hq]
    have hlen := dist_triangle p₀ q₀ 0
    rw [dist_zero_right, dist_zero_right] at hlen
    have hd := dist_triangle q₁ p₁ q₀
    rw [dist_comm q₁ p₁] at hd
    linarith only [hlen, hr₀, hr₁, href, hd, dist_triangle p₁ p₀ q₀, norm_nonneg p₀]
  have hyy := ratio_error_product hvar hq₂
  rw [show y₁ / q₁ / (y₀ / q₀) * (q₁ / q₀) = y₁/y₀ by field_simp, ratio_close_iff hy] at hyy
  have hlen := dist_triangle y₀ x₀ 0
  rw [dist_zero_right, dist_zero_right, dist_comm y₀ x₀] at hlen
  have hd := dist_triangle y₁ y₀ x₀
  rw [dist_comm y₀ x₀] at hd
  rw [div_sub_one hx, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hx), ← dist_eq_norm]
  linarith only [hlen, h₀, h₁, hd, dist_triangle x₁ y₁ x₀, hyy, norm_pos_iff.mpr hx]

theorem pair_error {a b c d : ℂ} {α D M : ℝ}
    (ha : dist c a ≤ α/128 * D) (hb : dist d b ≤ α/128 * D) (hm : α*D ≤ M) :
    dist (a-b) (c-d) ≤ M/64 := by
  rw [dist_eq_norm, show a-b-(c-d) = (a-c)-(b-d) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm a c, dist_comm b d]
  linarith only [ha, hb, hm]

end MandelbrotArea.Kurik.Rate
