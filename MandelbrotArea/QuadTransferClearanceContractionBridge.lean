module

public import MandelbrotArea.QuadTransferContractionCancellationBridge
public import MandelbrotArea.ClearLifts

/-!
# Pass 54: Pure Critical-Orbit Contraction Cap & Dynamical Cancellation via `Clear.Lift`

This module eliminates all external `Pullback` / `Eligible` / `InverseRadius` hypotheses from
Pass 53's contraction cap and dynamical cancellation theorems, using only the prebuilt
`.olean` modules `QuadTransferContractionCancellationBridge` and `ClearLifts`:

1. **Unconditional pointwise critical-orbit contraction cap (no `¬Ample c`, no `Pullback`!):**
   - `clear_lift_margin_lt_of_small_dyn_succ`: for **every** `InfiniteReturns c`, every `n : ℕ`,
     and every `r > 0`, if `∀ i < n, r ≤ ‖critical i c - critical n c‖` and
     `‖dyn c (n + 1)‖ ≤ 1 / 28`, then `r * ‖dyn c n‖ < 1 / 78`.
   - `exists_earlier_close_to_critical_of_small_dyn_succ`: for **every** `InfiniteReturns c`
     and **every** `n : ℕ`, `‖dyn c (n + 1)‖ ≤ 1 / 28` forces
     `0 < n ∧ ∃ i < n, ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧ ‖critical i c‖ * ‖dyn c n‖ < 1 / 32`.
   - `clearance_product_lt_of_small_dyn_succ`: for **every** `InfiniteReturns c`, `n : ℕ`, and
     `R > 0` with `∀ i < n, R ≤ ‖critical i c‖`, `‖dyn c (n + 1)‖ ≤ 1 / 28` forces
     `R * ‖dyn c n‖ < 1 / 32` (and if `‖critical n c‖ < R`, `(R - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78`).
   - `dyn_succ_gt_of_orbit_separation`: unconditional contrapositive — if
     `∀ i < n, 1 / 78 ≤ ‖critical i c - critical n c‖ * ‖dyn c n‖`, then `1 / 28 < ‖dyn c (n + 1)‖`.
2. **Pure critical-orbit `Charts` & dynamical cancellation on `¬Ample c`:**
   - `clear_lift_to_charts`: any `Clear.Lift c n r g` produces `Charts c n U V φ ψ` with
     `‖deriv ψ 0‖ = r` directly via `square_chart`.
   - `orbit_separation_cancellation_of_not_ample`: on `InfiniteReturns c ∧ ¬Ample c`, for any
     `L > 0`, eventually whenever `‖dyn c (n + 1)‖ ≤ L` and
     `∀ i < n, r ≤ ‖critical i c - critical n c‖` (`0 < r`),
     `r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (weights c n) ^ 2`.
   - `halfB_orbit_collision_and_cancellation_of_not_ample`: Half-B specialization combining the
     unconditional `1 / 78` critical-orbit collision with the `¬Ample c` dynamical cancellation bound.
3. **Pure critical-orbit conditional zero-area criterion:**
   - `infiniteReturns_orbit_separation_noncancellation_null`: zero-area criterion stated purely
     in terms of `‖critical i c - critical n c‖`, `‖critical n c‖`, and `dyn c i`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Clear

/-- **Unconditional pointwise critical-orbit contraction cap (no `¬Ample c`, no `Pullback`!):**
For every `InfiniteReturns c`, every `n : ℕ`, and every `r > 0`, if
`∀ i < n, r ≤ ‖critical i c - critical n c‖` and `‖dyn c (n + 1)‖ ≤ 1 / 28`, then
`r * ‖dyn c n‖ < 1 / 78`. -/
public theorem clear_lift_margin_lt_of_small_dyn_succ {c : ℂ} {n : ℕ} {r : ℝ}
    (s : InfiniteReturns c) (hr : 0 < r)
    (hsep : ∀ i < n, r ≤ ‖critical i c - critical n c‖)
    (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    r * ‖dyn c n‖ < 1 / 78 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨g, hl⟩ := Clear.lift hr hsep
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hdyn_ne : dyn c n ≠ 0 := s.nonzero n
  have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr hdyn_ne
  let h : ℂ → ℂ := fun y ↦ g ((y - critical n c) / (r : ℂ))
  have hmap : ∀ y ∈ ball (critical n c) r, (y - critical n c) / (r : ℂ) ∈ disk := by
    intro y hy
    simp only [disk, mem_ball_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le, div_lt_one hr]
    simpa [mem_ball, dist_eq_norm] using hy
  have hha : AnalyticOnNhd ℂ h (ball (critical n c) r) := by
    intro y hy
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (w - critical n c) / (r : ℂ)) y :=
      (analyticAt_id.sub analyticAt_const).div analyticAt_const hrC
    exact AnalyticAt.comp (f := fun w : ℂ ↦ (w - critical n c) / (r : ℂ)) (g := g)
      (hl.ana _ (hmap y hy)) hlin
  have hhinj : InjOn h (ball (critical n c) r) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hdiv_eq : (y₁ - critical n c) / (r : ℂ) = (y₂ - critical n c) / (r : ℂ) :=
      hl.injective (hmap y₁ hy₁) (hmap y₂ hy₂) heq
    exact sub_left_inj.mp ((div_left_inj' hrC).mp hdiv_eq)
  have hh0 : h (critical n c) = c := by
    dsimp only [h]
    rw [sub_self, zero_div, hl.mark]
  have hhinv : ∀ y ∈ ball (critical n c) r, (quad c)^[n] (h y) = y := by
    intro y hy
    have hsol := hl.solves _ (hmap y hy)
    dsimp only [target] at hsol
    rw [mul_div_cancel₀ _ hrC, add_sub_cancel] at hsol
    exact hsol
  let M_d : ℝ := 7 * ‖dyn c n‖
  have hM_pos : 0 < M_d := by positivity
  have hpost := postcritical_bound_of_univalent_inverse_branch
    (w := c) (q := n) (Δ := r) (M_d := M_d) (g := h)
    hr hdyn_ne le_rfl hnot hha hhinj hh0 hhinv
  have hcontr := deriv_quad_iterate_succ_le_of_postcritical_bound hM_pos hpost
  have hρ_pos : 0 < 1 / (4 * M_d) := by positivity
  have hzero : ‖(quad c)^[n + 1] 0‖ ≤ (1 - (1 / 2 : ℝ)) * (1 / (4 * M_d)) := by
    have heq : (quad c)^[n + 1] 0 = critical n c := by
      rw [Function.iterate_succ_apply, critical_eq]
      simp [quad]
    rw [heq]
    have hsucc : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    have hcrit_le : ‖critical n c‖ * ‖dyn c n‖ ≤ 1 / 56 := by linarith
    have htarget : (1 - (1 / 2 : ℝ)) * (1 / (4 * M_d)) = (1 / 56) / ‖dyn c n‖ := by
      dsimp only [M_d]
      field_simp [hdyn_pos.ne']
      ring
    rw [htarget, le_div_iff₀ hdyn_pos]
    exact hcrit_le
  exact s.exceptional_mem.2
    (attracting_of_contraction_disk hρ_pos (by norm_num) (by norm_num) hcontr hzero)

/-- **Unconditional pointwise earlier critical-orbit collision (no `¬Ample c`, at `c` itself!):**
For every `InfiniteReturns c` and every `n : ℕ`, if `‖dyn c (n + 1)‖ ≤ 1 / 28`, then
`0 < n` and there exists `i < n` with
`‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78` and `‖critical i c‖ * ‖dyn c n‖ < 1 / 32`. -/
public theorem exists_earlier_close_to_critical_of_small_dyn_succ {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    0 < n ∧ ∃ i < n,
      ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧
      ‖critical i c‖ * ‖dyn c n‖ < 1 / 32 := by
  have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
  let r : ℝ := 1 / (78 * ‖dyn c n‖)
  have hr : 0 < r := by positivity
  have hnot_all : ¬ ∀ i < n, r ≤ ‖critical i c - critical n c‖ := by
    intro hall
    have hlt := clear_lift_margin_lt_of_small_dyn_succ s hr hall hsmall
    have hmul : r * ‖dyn c n‖ = 1 / 78 := by
      dsimp only [r]
      field_simp [hdyn_pos.ne']
    linarith
  push Not at hnot_all
  obtain ⟨i, hi, hlt_r⟩ := hnot_all
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hdiff_lt : ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 := by
    have hmul := mul_lt_mul_of_pos_right hlt_r hdyn_pos
    have hr_eq : r * ‖dyn c n‖ = 1 / 78 := by
      dsimp only [r]
      field_simp [hdyn_pos.ne']
    linarith
  have hsucc : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  have hcrit_le : ‖critical n c‖ * ‖dyn c n‖ ≤ 1 / 56 := by linarith
  have hnorm_lt : ‖critical i c‖ * ‖dyn c n‖ < 1 / 32 := by
    have htri : ‖critical i c‖ ≤ ‖critical n c‖ + ‖critical i c - critical n c‖ :=
      norm_le_insert' (critical i c) (critical n c)
    have hmul : ‖critical i c‖ * ‖dyn c n‖ ≤
        ‖critical n c‖ * ‖dyn c n‖ + ‖critical i c - critical n c‖ * ‖dyn c n‖ := by
      nlinarith
    linarith
  exact ⟨hn_pos, i, hi, hdiff_lt, hnorm_lt⟩

/-- **Unconditional clearance-radius cap at small `‖dyn c (n + 1)‖`:**
For every `InfiniteReturns c`, `n : ℕ`, and `R > 0` with `∀ i < n, R ≤ ‖critical i c‖`,
if `‖dyn c (n + 1)‖ ≤ 1 / 28`, then `R * ‖dyn c n‖ < 1 / 32`, and whenever
`‖critical n c‖ < R`, `(R - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78`. -/
public theorem clearance_product_lt_of_small_dyn_succ {c : ℂ} {n : ℕ} {R : ℝ}
    (s : InfiniteReturns c) (hclear : ∀ i < n, R ≤ ‖critical i c‖)
    (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    R * ‖dyn c n‖ < 1 / 32 ∧
      (‖critical n c‖ < R → (R - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78) := by
  have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
  obtain ⟨_, i, hi, _, hnorm_lt⟩ := exists_earlier_close_to_critical_of_small_dyn_succ s hsmall
  have hR_lt : R * ‖dyn c n‖ < 1 / 32 := by
    have hle : R * ‖dyn c n‖ ≤ ‖critical i c‖ * ‖dyn c n‖ :=
      mul_le_mul_of_nonneg_right (hclear i hi) hdyn_pos.le
    exact hle.trans_lt hnorm_lt
  refine ⟨hR_lt, fun hlt ↦ ?_⟩
  have hr : 0 < R - ‖critical n c‖ := sub_pos.mpr hlt
  have hsep : ∀ j < n, R - ‖critical n c‖ ≤ ‖critical j c - critical n c‖ := by
    intro j hj
    have htri : ‖critical j c‖ ≤ ‖critical n c‖ + ‖critical j c - critical n c‖ :=
      norm_le_insert' (critical j c) (critical n c)
    linarith [hclear j hj]
  exact clear_lift_margin_lt_of_small_dyn_succ s hr hsep hsmall

/-- **Unconditional dynamical-derivative floor from critical-orbit separation:**
If `InfiniteReturns c` and `∀ i < n, 1 / 78 ≤ ‖critical i c - critical n c‖ * ‖dyn c n‖`,
then `1 / 28 < ‖dyn c (n + 1)‖`. -/
public theorem dyn_succ_gt_of_orbit_separation {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c)
    (hsep : ∀ i < n, 1 / 78 ≤ ‖critical i c - critical n c‖ * ‖dyn c n‖) :
    1 / 28 < ‖dyn c (n + 1)‖ := by
  by_contra hle
  push Not at hle
  obtain ⟨_, i, hi, hlt, _⟩ := exists_earlier_close_to_critical_of_small_dyn_succ s hle
  linarith [hsep i hi]

/-- **Unconditional `Clear.Lift → Charts` bridge:**
Any `Clear.Lift c n r g` produces `Charts c n U V φ ψ` with `‖deriv ψ 0‖ = r`. -/
public theorem clear_lift_to_charts {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ}
    (hl : Clear.Lift c n r g) :
    ∃ U V φ ψ, Charts c n U V φ ψ ∧ ‖deriv ψ 0‖ = r := by
  let ψ : ℂ → ℂ := fun x ↦ critical n c + (r : ℂ) * x
  have ha : AnalyticOnNhd ℂ ψ disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hi : InjOn ψ disk := fun _ _ _ _ e ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hl.pos.ne') (add_left_cancel e)
  have hv : DiskMap ψ (ψ '' disk) := DiskMap.of_bij ha ⟨mapsTo_image _ _, hi, surjOn_image _ _⟩
  let f : ℂ → ℂ := fun z ↦ g z - c
  have hb : AnalyticOnNhd ℂ f disk := fun z hz ↦ (hl.ana z hz).sub analyticAt_const
  have hk : InjOn f disk := fun z hz w hw hfw ↦ hl.injective hz hw (sub_left_inj.mp hfw)
  obtain ⟨φ, hj, hw, hy⟩ := square_chart hb hk (by simp [f, hl.mark])
  refine ⟨_, _, φ, ψ, ⟨hj, hv, hw, fun z hz ↦ ?_⟩, ?_⟩
  · rw [Function.iterate_succ_apply, quad, hy _ hz]
    change (quad c)^[n] (g (z ^ 2) - c + c) = target c n r (z ^ 2)
    rw [sub_add_cancel]
    exact hl.solves _ (disk_square hz)
  · have hd : HasDerivAt ψ (r : ℂ) 0 := by
      dsimp only [ψ, target]
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)).const_add (critical n c)
    rw [hd.deriv, Complex.norm_real, Real.norm_of_nonneg hl.pos.le]

/-- **Pure critical-orbit dynamical cancellation on `¬Ample c`:**
For any `L > 0`, on `InfiniteReturns c ∧ ¬Ample c`, eventually in `n`, `‖dyn c (n + 1)‖ ≤ L`
and `∀ i < n, r ≤ ‖critical i c - critical n c‖` (`0 < r`) force
`r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (weights c n) ^ 2`. -/
public theorem orbit_separation_cancellation_of_not_ample {c : ℂ} {L : ℝ}
    (s : InfiniteReturns c) (hL : 0 < L) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ r : ℝ, 0 < r →
      (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
        r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (weights c n) ^ 2 := by
  by_contra hcontra
  rw [Filter.not_eventually] at hcontra
  apply hnot
  apply Pushforward.score_sequence hL
  refine hcontra.mono fun n hn ↦ ?_
  push Not at hn
  obtain ⟨hdyn, r, hr, hsep, hgt⟩ := hn
  obtain ⟨g, hl⟩ := Clear.lift hr hsep
  obtain ⟨U, V, φ, ψ, hch, hψ⟩ := clear_lift_to_charts hl
  have hdeep : Deep c n ‖deriv ψ 0‖ := by
    rw [hψ, deep_iff (s.nonzero n)]
    exact hgt
  obtain ⟨G, hper, _, hscore⟩ := hch.deep_center hdeep (s.no_center n)
  exact ⟨hdyn, G, hper, hscore⟩

/-- **Half-B pure critical-orbit collision + cancellation on `¬Ample c`:**
On `InfiniteReturns c ∧ (∀ η > 0, ∃ m, ‖dyn c m‖ < η) ∧ ¬Ample c`, for every `0 < A ≤ 1 / 28`,
infinitely many `n` with `‖dyn c (n + 1)‖ ≤ A` simultaneously satisfy:
1. `0 < n ∧ ∃ i < n, ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧ ‖critical i c‖ * ‖dyn c n‖ < 1 / 32`, and
2. every `r > 0` with `∀ i < n, r ≤ ‖critical i c - critical n c‖` obeys
   `r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (weights c n) ^ 2`. -/
public theorem halfB_orbit_collision_and_cancellation_of_not_ample {c : ℂ} {A : ℝ}
    (s : InfiniteReturns c) (hA : 0 < A) (hA28 : A ≤ 1 / 28)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hnot : ¬Ample c) :
    ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ A ∧
      (0 < n ∧ ∃ i < n,
        ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧
        ‖critical i c‖ * ‖dyn c n‖ < 1 / 32) ∧
      (∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
        r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (weights c n) ^ 2) := by
  have hquad := low_halfB_quad_obstruction_of_not_ample s hA hA28 hinf hnot
  have hcancel := orbit_separation_cancellation_of_not_ample s hA hnot
  refine (hquad.and_eventually hcancel).mono fun n ⟨⟨hdyn, _, _, _, _⟩, hc⟩ ↦ ?_
  exact ⟨hdyn,
    exists_earlier_close_to_critical_of_small_dyn_succ s (hdyn.trans hA28),
    hc hdyn⟩

/-- **Pure critical-orbit conditional zero-area criterion (no `Pullback`/`InverseRadius`!):**
The set of `InfiniteReturns` parameters admitting some `L > 0` and infinitely many `n` with
`‖dyn c (n + 1)‖ ≤ L` and a critical-orbit separation `r > 0`
(`∀ i < n, r ≤ ‖critical i c - critical n c‖`) satisfying
`4096 * ‖critical n c‖ * (weights c n) ^ 2 < r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2`
has planar Lebesgue measure zero. -/
public theorem infiniteReturns_orbit_separation_noncancellation_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ L : ℝ, 0 < L ∧ ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ L ∧ ∃ r : ℝ, 0 < r ∧
          (∀ i < n, r ≤ ‖critical i c - critical n c‖) ∧
          4096 * ‖critical n c‖ * (weights c n) ^ 2 <
            r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨s, L, hL, hfreq⟩
  refine ⟨s.exceptional_mem.1, ?_⟩
  by_contra hnot
  have hev := orbit_separation_cancellation_of_not_ample s hL hnot
  obtain ⟨n, ⟨hdyn, r, hr, hsep, hgt⟩, hle⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge (hle hdyn r hr hsep) hgt

end
end MandelbrotArea.Periods
