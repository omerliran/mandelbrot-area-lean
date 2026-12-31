module

public import MandelbrotArea.Attracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A confocal ellipse separating the critical orbit from the reflected fixed point

The strict inequality needed for the two-parameter series with partner −2
follows from the first image of the critical value and a backward invariant
ellipse. No subdivision into parameter boxes is used.
-/

open Function

namespace MandelbrotArea.PartnerEllipse

noncomputable section

private def excess (z : ℂ) : ℝ := ‖z - 2‖ + ‖z + 2‖ - 4

private lemma escapeStep (c z : ℂ) :
    4 * excess z + (excess z)^2 / 2 - 2 * ‖c + 2‖ ≤ excess (quad c z) := by
  have hp : ‖z - 2‖ ^ 2 + ‖z + 2‖ ^ 2 = 2 * ‖z‖ ^ 2 + 8 := by
    simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add]
    norm_num
    ring
  have ht : ‖z ^ 2 - 4‖ - ‖quad c z - 2‖ ≤ ‖c + 2‖ := by
    have h := norm_sub_norm_le (z ^ 2 - 4) (quad c z - 2)
    rwa [show z ^ 2 - 4 - (quad c z - 2) = -(c + 2) by unfold quad; ring, norm_neg] at h
  have hu : ‖z ^ 2‖ - ‖quad c z + 2‖ ≤ ‖c + 2‖ := by
    have h := norm_sub_norm_le (z ^ 2) (quad c z + 2)
    rwa [show z ^ 2 - (quad c z + 2) = -(c + 2) by unfold quad; ring, norm_neg] at h
  rw [show z ^ 2 - 4 = (z - 2) * (z + 2) by ring, norm_mul] at ht
  rw [norm_pow] at hu
  unfold excess
  linarith only [hp, ht, hu]

private lemma confined {c z : ℂ} {t : ℝ} (ht : 0 < t) (hr : ‖c + 2‖ = t * (6 + t) / 4)
    (hb : ∃ R : ℝ, ∀ n : ℕ, ‖(quad c)^[n] z‖ ≤ R) : excess z ≤ t := by
  obtain ⟨R, h⟩ := hb
  by_contra! hgt
  let d := excess z - t
  have pos : 0 < d := sub_pos.mpr hgt
  have grows (n : ℕ) : t + (n + 1 : ℝ) * d ≤ excess ((quad c)^[n] z) := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      let y := (quad c)^[n] z
      have he : t ≤ excess y := le_trans (le_add_of_nonneg_right (by positivity)) ih
      rw [iterate_succ_apply']
      push_cast
      have hs := pow_le_pow_left₀ ht.le he 2
      have hn : 0 ≤ (n : ℝ) * d := by positivity
      change t + ((n : ℝ) + 1) * d ≤ excess y at ih
      change _ ≤ excess (quad c y)
      linarith only [ih, hs, escapeStep c y, hr, hn, pos]
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * R + 2 * ‖(2 : ℂ)‖) / d)
  have hg := grows n
  unfold excess at hg
  linarith only [hg, h n, (div_lt_iff₀ pos).mp hn, ht, pos,
    norm_sub_le ((quad c)^[n] z) 2, norm_add_le ((quad c)^[n] z) 2]

private def y (r x : ℝ) := r^2 * (9 - 6*x + r^2)
private def w (r x : ℝ) := y r x + 16 - 24*x + 16*x^2 - 8*r^2

private lemma excluded {t r : ℝ} (ht : 0 < t) (hr : r = t * (6 + t) / 4) :
    ((4+t)^2 - y r t - w r t)^2 < 4 * y r t * w r t := by
  have eq : 4 * y r t * w r t - ((4+t)^2 - y r t - w r t)^2 =
      t^2 / 64 * ((130 - 85*t^2)^2 + t * (39 - 92*t)^2 +
        (508 + 15*t + 92*t^2 + 48*t^3 + 167*t^4 + 2496*t^5 + 408*t^6 + 32*t^7 + t^8)) := by
    rw [hr]
    unfold w y
    ring
  rw [← sub_pos, eq]
  positivity

private lemma ellipse {t r x a b : ℝ} (ht : 0 < t) (hr : r = t * (6 + t) / 4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hay : a^2 = y r x) (hbw : b^2 = w r x)
    (hs : a + b ≤ 4 + t) : t < x := by
  by_contra! hx
  have hy : y r t ≤ a^2 := by
    rw [hay]
    unfold y
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have f : 0 ≤ 6 * r^2 + 24 - 16 * (x + t) := by
    have hp : 3 * t / 2 ≤ r := by nlinarith only [hr, sq_nonneg t]
    nlinarith only [pow_le_pow_left₀ (by positivity) hp 2, hx, sq_nonneg t, sq_nonneg (3*t-4)]
  have hw : w r t ≤ b^2 := by
    rw [hbw]
    unfold w y
    linarith only [mul_nonneg (sub_nonneg.mpr hx) f]
  have hpos : 0 ≤ y r t := by
    have hrt : t ≤ r := by nlinarith only [hr, ht, sq_nonneg t]
    exact mul_nonneg (sq_nonneg _) (by
      linarith only [pow_le_pow_left₀ ht.le hrt 2, sq_nonneg (3 - t)])
  have hu : 2 * a * b ≤ (4+t)^2 - y r t - w r t := by
    linarith only [hy, hw, pow_le_pow_left₀ (add_nonneg ha hb) hs 2]
  have hv : y r t * w r t ≤ a^2 * b^2 :=
    (mul_le_mul_of_nonneg_left hw hpos).trans
      (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  linarith only [hv, pow_le_pow_left₀ (by positivity) hu 2, excluded ht hr]

private lemma firstImage (c : ℂ) :
    ‖quad c c - 2‖ ^ 2 = y ‖c + 2‖ (c + 2).re ∧
    ‖quad c c + 2‖ ^ 2 = w ‖c + 2‖ (c + 2).re := by
  unfold w y quad
  constructor <;> simp only [Complex.sq_norm, Complex.normSq_apply]
  all_goals
    norm_num [pow_two, Complex.mul_re, Complex.mul_im]
    ring

/-- For the partner parameter −2 the full filled Julia set satisfies
the strict distance comparison, with a common positive margin. -/
public theorem separation {c : ℂ} (hc : c ∈ M) (hne : c ≠ -2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, (∃ R : ℝ, ∀ n : ℕ, ‖(quad c)^[n] z‖ ≤ R) →
      ‖2 - z‖ + ε ≤ ‖4 + c - z‖ := by
  let t := Real.sqrt (9 + 4 * ‖c + 2‖) - 3
  have hp : 0 < ‖c + 2‖ := norm_pos_iff.mpr (by
    intro hz
    exact hne (eq_neg_of_add_eq_zero_left hz))
  have hs := Real.sq_sqrt (show 0 ≤ 9 + 4 * ‖c + 2‖ by positivity)
  have ht : 0 < t := by
    unfold t
    nlinarith [Real.sqrt_nonneg (9 + 4 * ‖c + 2‖)]
  have hr : ‖c + 2‖ = t * (6+t) / 4 := by unfold t; linarith only [hs]
  have hm : ∃ R : ℝ, ∀ n : ℕ, ‖(quad c)^[n] (quad c c)‖ ≤ R := by
    obtain ⟨R, h⟩ := hc
    refine ⟨R, fun n ↦ ?_⟩
    have h0 : quad c 0 = c := by simp [quad]
    have hn : ‖(quad c)^[n + 2] 0‖ ≤ R := h (n + 2)
    rwa [iterate_succ_apply, h0, iterate_succ_apply] at hn
  obtain ⟨hy, hw⟩ := firstImage c
  have hex := confined ht hr hm
  unfold excess at hex
  have hx := ellipse ht hr (norm_nonneg _) (norm_nonneg _) hy hw (by linarith only [hex])
  refine ⟨(c+2).re - t, sub_pos.mpr hx, fun z hz ↦ ?_⟩
  have ez := confined ht hr hz
  unfold excess at ez
  rw [norm_sub_rev]
  have h₁ := Complex.re_le_norm (z + 2)
  have h₂ := Complex.re_le_norm (4 + c - z)
  norm_num at h₁ h₂ ⊢
  linarith only [ez, h₁, h₂]

end
end MandelbrotArea.PartnerEllipse
