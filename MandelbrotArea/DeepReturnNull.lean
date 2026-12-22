module

public import MandelbrotArea.DeepCoverage
public import MandelbrotArea.InfiniteReturnsNullCriteria
public import MandelbrotArea.PushRingCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deep-return, critical-orbit gap, and clearance zero-area criteria on `InfiniteReturns`

This module bridges `Renorm.Deep`, `Charts.deep_center`, `Pushforward.gap_charts`,
`Pushforward.gap_clear`, `Pushforward.score_sequence`, `Pushforward.Rings.coverage`,
and `DeepCoverage.deep_coverage` into unconditional planar measure-zero criteria and
sharp contrapositive obstructions on `Renorm.InfiniteReturns`.

In particular:
- `infiniteReturns_deep_charts_null` eliminates both the shrinking-scale condition and
  the uniform transversality constant from `infiniteReturns_charts_transversality_null`.
- `infiniteReturns_deep_gap_null` and `infiniteReturns_deep_clearance_null` eliminate
  renormalization charts and inverse branches completely, depending only on the critical
  orbit `critical i c` and `dyn c i` at the single parameter `c`.
- `infiniteReturns_poly_gap_null`, `infiniteReturns_poly_clearance_null`, and
  `infiniteReturns_deep_deriv_gap_null` also eliminate `weights c n` via
  `(no_short hinf n).mass`.
- `infiniteReturns_leap_null` gives a zero-area criterion without any lower bound on
  `deriv (critical n) c` or `∑ (dyn c i)⁻¹`.
- `infiniteReturns_null_iff_core_synchronized_deep_obstruction` sharpens the remaining
  measure-zero problem on `InfiniteReturns` by intersecting `coreExceptional ∩ Synchronized`
  with the simultaneous failure of all deep-gap, deep-return, and leap criteria.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence

/-! ### 1. Deep-chart zero-area criterion (no shrinking scale, no uniform `C_T`) -/

/-- Infinitely many bounded-multiplier returns carrying a `Deep` chart force `Ample c`. -/
public theorem ample_of_frequently_deep_charts {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ (U V : Set ℂ) (φ ψ : ℂ → ℂ), Charts c n U V φ ψ ∧ Deep c n ‖deriv ψ 0‖) :
    Ample c := by
  apply Pushforward.score_sequence hL
  refine hfreq.mono fun n ⟨hbound, U, V, φ, ψ, hcharts, hdeep⟩ ↦ ?_
  obtain ⟨G, hper, _, hscore⟩ := hcharts.deep_center hdeep (hinf.no_center n)
  exact ⟨hbound, G, hper, hscore⟩

/-- Zero planar measure for `InfiniteReturns` parameters with infinitely many
bounded-multiplier returns carrying a `Deep` chart. -/
public theorem infiniteReturns_deep_charts_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ (U V : Set ℂ) (φ ψ : ℂ → ℂ), Charts c n U V φ ψ ∧ Deep c n ‖deriv ψ 0‖} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_deep_charts hinf hL hfreq⟩

/-! ### 2. Pure critical-orbit gap and clearance zero-area criteria (no charts, no inverse branches) -/

/-- Infinitely many bounded-multiplier returns satisfying the deep-gap inequality
purely along the critical orbit force `Ample c`, with no chart or inverse-branch hypothesis. -/
public theorem ample_of_frequently_deep_gap {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
        4096 * ‖critical n c‖ * (weights c n) ^ 2 <
          R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2) :
    Ample c := by
  apply ample_of_frequently_deep_charts hinf hL
  refine hfreq.mono fun n ⟨hbound, R, hR, hgap, hdeep⟩ ↦ ?_
  obtain ⟨U, V, φ, ψ, hcharts, hderiv⟩ := Pushforward.gap_charts hR hgap
  refine ⟨hbound, U, V, φ, ψ, hcharts, ?_⟩
  rw [hderiv, deep_iff (hinf.nonzero n)]
  exact hdeep

/-- Zero planar measure for `InfiniteReturns` parameters satisfying the pure critical-orbit
deep-gap criterion. -/
public theorem infiniteReturns_deep_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
          4096 * ‖critical n c‖ * (weights c n) ^ 2 <
            R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_deep_gap hinf hL hfreq⟩

/-- Infinitely many bounded-multiplier returns with `clearance c n B` satisfying the
deep-clearance inequality force `Ample c`. -/
public theorem ample_of_frequently_deep_clearance {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ B : ℝ, 0 < B ∧ clearance c n B ∧
        8192 * ‖critical n c‖ * (weights c n) ^ 2 <
          B * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2) :
    Ample c := by
  apply ample_of_frequently_deep_gap hinf hL
  refine hfreq.mono fun n ⟨hbound, B, hB, hclear, hdeep⟩ ↦ ?_
  have hsum_le : ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ≤ weights c n := by
    simpa [weights] using norm_sum_le (Finset.range (n + 1)) (fun i ↦ (dyn c i)⁻¹)
  have hsq_le : ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ (weights c n) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  have hw_pos : 0 < (weights c n) ^ 2 := sq_pos_of_pos (weights_pos c n)
  have hB_gt : 8192 * ‖critical n c‖ < B := by
    have h1 : 8192 * ‖critical n c‖ * (weights c n) ^ 2 < B * (weights c n) ^ 2 :=
      hdeep.trans_le (mul_le_mul_of_nonneg_left hsq_le hB.le)
    exact (mul_lt_mul_iff_left₀ hw_pos).mp h1
  have h2 : 2 * ‖critical n c‖ ≤ B := by
    linarith [norm_nonneg (critical n c)]
  refine ⟨hbound, B / 2, half_pos hB, Pushforward.gap_clear hclear h2, ?_⟩
  linarith

/-- Zero planar measure for `InfiniteReturns` parameters satisfying the deep-clearance
criterion. -/
public theorem infiniteReturns_deep_clearance_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ B : ℝ, 0 < B ∧ clearance c n B ∧
          8192 * ‖critical n c‖ * (weights c n) ^ 2 <
            B * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_deep_clearance hinf hL hfreq⟩

/-! ### 3. Polynomial-weight and parameter-derivative gap criteria (eliminating `weights c n`) -/

/-- Eliminating `weights c n` via `(no_short hinf n).mass : weights c n ≤ (n + 1)^4`. -/
public theorem ample_of_frequently_poly_gap {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
        4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 <
          R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2) :
    Ample c := by
  apply ample_of_frequently_deep_gap hinf hL
  refine hfreq.mono fun n ⟨hbound, R, hR, hgap, hpoly⟩ ↦ ?_
  have hw_sq : (weights c n) ^ 2 ≤ ((n : ℝ) + 1) ^ 8 := by
    have hmass := (no_short hinf n).mass
    calc
      (weights c n) ^ 2 ≤ (((n : ℝ) + 1) ^ 4) ^ 2 :=
        pow_le_pow_left₀ (weights_pos c n).le hmass 2
      _ = ((n : ℝ) + 1) ^ 8 := by ring
  refine ⟨hbound, R, hR, hgap, lt_of_le_of_lt ?_ hpoly⟩
  exact mul_le_mul_of_nonneg_left hw_sq (by positivity)

/-- Zero planar measure for `InfiniteReturns` parameters satisfying the polynomial-weight
critical-orbit gap criterion. -/
public theorem infiniteReturns_poly_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
          4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 <
            R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_poly_gap hinf hL hfreq⟩

/-- Eliminating `weights c n` in the clearance criterion. -/
public theorem ample_of_frequently_poly_clearance {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ B : ℝ, 0 < B ∧ clearance c n B ∧
        8192 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 <
          B * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2) :
    Ample c := by
  apply ample_of_frequently_deep_clearance hinf hL
  refine hfreq.mono fun n ⟨hbound, B, hB, hclear, hpoly⟩ ↦ ?_
  have hw_sq : (weights c n) ^ 2 ≤ ((n : ℝ) + 1) ^ 8 := by
    have hmass := (no_short hinf n).mass
    calc
      (weights c n) ^ 2 ≤ (((n : ℝ) + 1) ^ 4) ^ 2 :=
        pow_le_pow_left₀ (weights_pos c n).le hmass 2
      _ = ((n : ℝ) + 1) ^ 8 := by ring
  refine ⟨hbound, B, hB, hclear, lt_of_le_of_lt ?_ hpoly⟩
  exact mul_le_mul_of_nonneg_left hw_sq (by positivity)

/-- Zero planar measure for `InfiniteReturns` parameters satisfying the polynomial-weight
clearance criterion. -/
public theorem infiniteReturns_poly_clearance_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ B : ℝ, 0 < B ∧ clearance c n B ∧
          8192 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 <
            B * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_poly_clearance hinf hL hfreq⟩

/-- Parameter-derivative form of the polynomial-weight gap criterion (no `weights c n`,
no inverse-derivative sum, no charts, no inverse branches). -/
public theorem ample_of_frequently_deep_deriv_gap {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
        4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8 <
          R * ‖deriv (critical n) c‖ ^ 2) :
    Ample c := by
  apply ample_of_frequently_poly_gap hinf hL
  refine hfreq.mono fun n ⟨hbound, R, hR, hgap, hderiv⟩ ↦ ?_
  have hdn : dyn c n ≠ 0 := hinf.nonzero n
  have hdn_pos : 0 < ‖dyn c n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdn)
  have hratio : ‖deriv (critical n) c‖ ^ 2 =
      ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 2 := by
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (ratio_up_to hdn)
    simp only [norm_div, div_pow] at h1
    exact (div_eq_iff hdn_pos.ne').mp h1
  refine ⟨hbound, R, hR, hgap, ?_⟩
  apply (mul_lt_mul_iff_right₀ hdn_pos).mp
  calc
    ‖dyn c n‖ ^ 2 * (4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8)
        = 4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8 := by ring
    _ < R * ‖deriv (critical n) c‖ ^ 2 := hderiv
    _ = ‖dyn c n‖ ^ 2 * (R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2) := by
      rw [hratio]; ring

/-- Zero planar measure for `InfiniteReturns` parameters satisfying the parameter-derivative
gap criterion. -/
public theorem infiniteReturns_deep_deriv_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
          4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8 <
            R * ‖deriv (critical n) c‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_deep_deriv_gap hinf hL hfreq⟩

/-! ### 4. Derivative-free `Leap` zero-area criterion -/

/-- Zero planar measure for `InfiniteReturns` parameters with infinitely many
bounded-multiplier `Pushforward.Rings.Leap` returns (requiring no lower bound on
`deriv (critical n) c` or `∑ (dyn c i)⁻¹`). -/
public theorem infiniteReturns_leap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧ Pushforward.Rings.Leap c n} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, Pushforward.Rings.coverage hinf hL hfreq⟩

/-! ### 5. Sharp contrapositive obstructions on `InfiniteReturns ∧ ¬Ample` -/

/-- Every non-ample `InfiniteReturns` parameter eventually violates `Deep` at every
bounded-multiplier chart. -/
public theorem nonAmple_deep_charts_obstruction {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hna : ¬ Ample c) (hL : 0 < L) :
    ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ (U V : Set ℂ) (φ ψ : ℂ → ℂ), Charts c n U V φ ψ →
        ‖deriv ψ 0‖ * ‖deriv (critical n) c‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (‖dyn c n‖ * weights c n) ^ 2 := by
  have hnot := not_frequently.mp fun h ↦ hna (ample_of_frequently_deep_charts hinf hL h)
  filter_upwards [hnot] with n hn hbound U V φ ψ hcharts
  exact le_of_not_gt fun hdeep ↦ hn ⟨hbound, U, V, φ, ψ, hcharts, hdeep⟩

/-- Every non-ample `InfiniteReturns` parameter eventually violates the deep-gap
inequality at every bounded-multiplier return. -/
public theorem nonAmple_deep_gap_obstruction {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hna : ¬ Ample c) (hL : 0 < L) :
    ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
        R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (weights c n) ^ 2 := by
  have hnot := not_frequently.mp fun h ↦ hna (ample_of_frequently_deep_gap hinf hL h)
  filter_upwards [hnot] with n hn hbound R hR hgap
  exact le_of_not_gt fun hdeep ↦ hn ⟨hbound, R, hR, hgap, hdeep⟩

/-- Every non-ample `InfiniteReturns` parameter eventually has no `DeepReturn` at all
(unconditionally, without any `‖dyn c (n + 1)‖ ≤ L` bound). -/
public theorem nonAmple_deep_return_obstruction {c : ℂ} (hna : ¬ Ample c) :
    ∀ᶠ n in atTop, ¬ DeepReturn c n := by
  exact not_frequently.mp fun h ↦ hna (deep_coverage h).2.2

/-- Exact reduction of `volume {c | InfiniteReturns c} = 0` to core-exceptional
synchronized parameters that simultaneously satisfy the deep-gap, deep-return, and
ring-leap obstructions. -/
public theorem infiniteReturns_null_iff_core_synchronized_deep_obstruction :
    ∃ A : ℝ, 0 < A ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          Ramified.Landing.Synchronized c A ∧
          (∀ᶠ n in atTop, ¬ DeepReturn c n) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
              R * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
                4096 * ‖critical n c‖ * (weights c n) ^ 2) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ∀ B : ℝ, 0 < B → clearance c n B →
              B ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
                ((n : ℝ) + 1) ^ 12 * ‖critical n c‖)} = 0) := by
  obtain ⟨A, hA, hiff⟩ := infiniteReturns_null_iff_core_synchronized
  refine ⟨A, hA, ?_⟩
  rw [hiff]
  constructor
  · intro h0
    refine measure_mono_null ?_ h0
    rintro c ⟨hinf, hcore, hsync, _⟩
    exact ⟨hinf, hcore, hsync⟩
  · intro h0
    refine measure_mono_null (fun c ⟨hinf, hcore, hsync⟩ ↦ ?_) h0
    have hna : ¬ Ample c := hcore.2.2.2.2.2.2
    exact ⟨hinf, hcore, hsync,
      nonAmple_deep_return_obstruction hna,
      fun L hL ↦ nonAmple_deep_gap_obstruction hinf hna hL,
      fun L hL ↦ Pushforward.Rings.obstruction hinf hL hna⟩

end
end MandelbrotArea.Periods
