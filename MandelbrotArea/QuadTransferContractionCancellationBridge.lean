module

public import MandelbrotArea.QuadTransferPullbackInverseRadiusBridge
public import MandelbrotArea.InverseBranchNull
public import MandelbrotArea.DeepSublevel
public import MandelbrotArea.PushInverseFind

/-!
# Pass 53: Unconditional Pullback Contraction Cap, Purely Dynamical Cancellation, and Half-B Triple Obstruction

This module uses only prebuilt `.olean` modules (`QuadTransferPullbackInverseRadiusBridge`,
`InverseBranchNull`, `DeepSublevel`, `PushInverseFind`) to prove:

1. **Unconditional pointwise Pullback contraction cap (no `¬Ample c` needed!):**
   - `pullback_margin_lt_of_small_dyn_succ`: for **every** `InfiniteReturns c`, every `n`, and
     every `Pullback c 0 n r g` with `c ∈ g '' disk`, if `‖dyn c (n + 1)‖ ≤ 1 / 28`, then
     `(r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78` (and `r * ‖dyn c n‖ < 1 / 32`).
     Proof: rescale `g` to `h : z ↦ g (z / r)` on `ball (critical n c) (r - ‖critical n c‖)`;
     if `1 / 78 ≤ (r - ‖critical n c‖) * ‖dyn c n‖`, then
     `postcritical_bound_of_univalent_inverse_branch` +
     `deriv_quad_iterate_succ_le_of_postcritical_bound` + `attracting_of_contraction_disk`
     force `c ∈ attracting`, contradicting `InfiniteReturns c`.
   - `eligible_margin_lt_of_small_dyn_succ`: specialization to every `Eligible c n` with
     `‖dyn c (n + 1)‖ ≤ 1 / 28`.
   - `pullback_dyn_succ_gt_of_large_margin`: unconditional contrapositive — any `Pullback`
     covering `c` with `1 / 78 ≤ (r - ‖critical n c‖) * ‖dyn c n‖` forces `1 / 28 < ‖dyn c (n + 1)‖`.
2. **Purely dynamical cancellation bound on `¬Ample c`:**
   - `inverseRadius_cancellation_of_not_ample`: eliminates `deriv (critical n) c` and `‖dyn c n‖`
     from Pass 52's obstruction via `Renorm.ratio_up_to`, yielding
     `(R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (weights c n) ^ 2`.
3. **Additional `¬Ample c` obstructions at low-derivative returns:**
   - `sublevel_earlier_return_of_not_ample`: via `Sublevel.deep_coverage`, eventually whenever
     `‖dyn c (n + 1)‖ ≤ A`, some `x ∈ Sublevel.piece c (n + 1) (32 * A)` and `i < n` satisfy
     `‖critical i x‖ * ‖dyn x n‖ < 1000 * (64 * A + 1)`.
   - `nearby_opening_obstruction_of_not_ample`: via `Pushforward.Nearby.covered`, eventually
     whenever `‖dyn c (n + 1)‖ ≤ A`, `¬Pushforward.Nearby.opens c n`.
4. **Half-B unified triple obstruction & conditional zero-area criterion:**
   - `low_halfB_quad_obstruction_of_not_ample`: on Half B (`inf_m ‖dyn c m‖ = 0`) and `¬Ample c`,
     for every `0 < A ≤ 1 / 28`, infinitely many `n` with `‖dyn c (n + 1)‖ ≤ A` simultaneously
     obey the unconditional Pullback margin cap, the purely dynamical cancellation bound,
     the sublevel earlier-return collision, and `¬Pushforward.Nearby.opens c n`.
   - `infiniteReturns_dynamical_noncancellation_null`: conditional planar zero-area criterion
     for parameters with infinitely many low-next `InverseRadius` returns violating the
     dynamical cancellation inequality.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction

/-- **Unconditional pointwise Pullback margin cap (no `¬Ample c` needed!):**
For every `InfiniteReturns c`, every `n : ℕ`, and every `Pullback c 0 n r g` with
`c ∈ g '' disk`, if `‖dyn c (n + 1)‖ ≤ 1 / 28`, then
`(r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78` and `r * ‖dyn c n‖ < 1 / 32`. -/
public theorem pullback_margin_lt_of_small_dyn_succ {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ}
    (s : InfiniteReturns c) (hp : Pullback c 0 n r g) (hcov : c ∈ g '' disk)
    (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    (r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78 ∧ r * ‖dyn c n‖ < 1 / 32 := by
  obtain ⟨v, hv, hgv⟩ := hcov
  have hr : 0 < r := hp.pos
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hdyn_ne : dyn c n ≠ 0 := s.nonzero n
  have hdyn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr hdyn_ne
  have hcrit_eq : critical n c = (r : ℂ) * v := by
    have hsol := hp.solves v hv
    rw [hgv, zero_add] at hsol
    simpa only [critical_eq] using hsol
  have hΔ : 0 < r - ‖critical n c‖ := by
    have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    have hnorm : ‖critical n c‖ = r * ‖v‖ := by
      rw [hcrit_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  have hmargin : (r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78 := by
    by_contra hnot
    push Not at hnot
    let Δ : ℝ := r - ‖critical n c‖
    let h : ℂ → ℂ := fun z ↦ g (z / (r : ℂ))
    have hsub : ball (critical n c) Δ ⊆ ball (0 : ℂ) r := by
      intro z hz
      rw [mem_ball_zero_iff]
      rw [mem_ball, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖critical n c‖ + ‖z - critical n c‖ := norm_le_insert' z (critical n c)
      linarith
    have hdiv_mem : ∀ z ∈ ball (0 : ℂ) r, z / (r : ℂ) ∈ disk := by
      intro z hz
      simp only [disk, mem_ball_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact mem_ball_zero_iff.mp hz
    have hha : AnalyticOnNhd ℂ h (ball (critical n c) Δ) := by
      intro z hz
      have hzr := hdiv_mem z (hsub hz)
      have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ w / (r : ℂ)) z :=
        analyticAt_id.div analyticAt_const hrC
      exact AnalyticAt.comp (f := fun w : ℂ ↦ w / (r : ℂ)) (g := g) (hp.ana (z / (r : ℂ)) hzr) hdiv
    have hhinj : InjOn h (ball (critical n c) Δ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hdiv_mem z₁ (hsub hz₁)
      have h2 := hdiv_mem z₂ (hsub hz₂)
      have hdiv_eq : z₁ / (r : ℂ) = z₂ / (r : ℂ) := hp.inj h1 h2 heq
      exact (div_left_inj' hrC).mp hdiv_eq
    have hh0 : h (critical n c) = c := by
      dsimp only [h]
      rw [hcrit_eq, mul_div_cancel_left₀ v hrC, hgv]
    have hhinv : ∀ y ∈ ball (critical n c) Δ, (quad c)^[n] (h y) = y := by
      intro y hy
      have hyr := hdiv_mem y (hsub hy)
      have hsol := hp.solves (y / (r : ℂ)) hyr
      rw [zero_add, mul_div_cancel₀ y hrC] at hsol
      exact hsol
    let M_d : ℝ := 7 * ‖dyn c n‖
    have hM_pos : 0 < M_d := by positivity
    have hpost := postcritical_bound_of_univalent_inverse_branch
      (w := c) (q := n) (Δ := Δ) (M_d := M_d) (g := h)
      hΔ hdyn_ne le_rfl hnot hha hhinj hh0 hhinv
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
    have hattr : c ∈ attracting :=
      attracting_of_contraction_disk hρ_pos (by norm_num) (by norm_num) hcontr hzero
    exact s.exceptional_mem.2 hattr
  have hsucc : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  have hr_bound : r * ‖dyn c n‖ < 1 / 32 := by
    have h1 : ‖critical n c‖ * ‖dyn c n‖ ≤ 1 / 56 := by linarith
    have h2 : r * ‖dyn c n‖ = (r - ‖critical n c‖) * ‖dyn c n‖ + ‖critical n c‖ * ‖dyn c n‖ := by
      ring
    linarith
  exact ⟨hmargin, hr_bound⟩

/-- **Unconditional `Eligible` margin cap at small `‖dyn c (n + 1)‖` (no `¬Ample c` needed!):**
For every `InfiniteReturns c` and `Eligible c n` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, there exists a
`Pullback c 0 n r g` covering `c` with `(r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78` and
`r * ‖dyn c n‖ < 1 / 32`. -/
public theorem eligible_margin_lt_of_small_dyn_succ {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hel : Eligible c n) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ r g, Pullback c 0 n r g ∧ c ∈ g '' disk ∧
      (r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78 ∧ r * ‖dyn c n‖ < 1 / 32 := by
  obtain ⟨r, g, hp, hcov⟩ := hel
  have ⟨hm, hr⟩ := pullback_margin_lt_of_small_dyn_succ s hp hcov hsmall
  exact ⟨r, g, hp, hcov, hm, hr⟩

/-- **Unconditional dynamical-derivative floor from large Pullback margin (no `¬Ample c` needed!):**
If `InfiniteReturns c`, `Pullback c 0 n r g`, `c ∈ g '' disk`, and
`1 / 78 ≤ (r - ‖critical n c‖) * ‖dyn c n‖`, then `1 / 28 < ‖dyn c (n + 1)‖`. -/
public theorem pullback_dyn_succ_gt_of_large_margin {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ}
    (s : InfiniteReturns c) (hp : Pullback c 0 n r g) (hcov : c ∈ g '' disk)
    (hlarge : 1 / 78 ≤ (r - ‖critical n c‖) * ‖dyn c n‖) :
    1 / 28 < ‖dyn c (n + 1)‖ := by
  by_contra hle
  push Not at hle
  have ⟨hm, _⟩ := pullback_margin_lt_of_small_dyn_succ s hp hcov hle
  linarith

/-- **Purely dynamical cancellation bound on `¬Ample c`:**
Eliminating `deriv (critical n) c` and `‖dyn c n‖` via `Renorm.ratio_up_to`, for any `L > 0`,
on `InfiniteReturns c ∧ ¬Ample c`, eventually in `n`, `‖dyn c (n + 1)‖ ≤ L` and
`InverseRadius c n R` force
`(R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (weights c n) ^ 2`. -/
public theorem inverseRadius_cancellation_of_not_ample {c : ℂ} {L : ℝ}
    (s : InfiniteReturns c) (hL : 0 < L) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ R : ℝ, InverseRadius c n R →
      (R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
        4096 * ‖critical n c‖ * (weights c n) ^ 2 := by
  filter_upwards [inverseRadius_not_deep_of_not_ample s hL hnot] with n hbound hdyn R hinv
  have h1 := hbound hdyn R hinv
  have hd_ne : dyn c n ≠ 0 := s.nonzero n
  have hd_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr hd_ne
  have hratio : deriv (critical n) c =
      (∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹) * dyn c n := by
    have hr := ratio_up_to hd_ne
    exact (div_eq_iff hd_ne).mp hr
  have hnorm_deriv : ‖deriv (critical n) c‖ =
      ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ * ‖dyn c n‖ := by
    rw [hratio, norm_mul]
  rw [hnorm_deriv] at h1
  have h2 :
      ((R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2) * ‖dyn c n‖ ^ 2 ≤
        (4096 * ‖critical n c‖ * (weights c n) ^ 2) * ‖dyn c n‖ ^ 2 := by
    nlinarith [sq_nonneg ‖dyn c n‖]
  exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hd_pos)

/-- **Sublevel earlier-return collision on `¬Ample c`:**
For any `A > 0`, on `¬Ample c`, eventually whenever `‖dyn c (n + 1)‖ ≤ A`, there exist
`x ∈ Sublevel.piece c (n + 1) (32 * A)` and `i < n` with
`‖critical i x‖ * ‖dyn x n‖ < 1000 * (64 * A + 1)`. -/
public theorem sublevel_earlier_return_of_not_ample {c : ℂ} {A : ℝ}
    (hA : 0 < A) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A →
      ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
        ‖critical i x‖ * ‖dyn x n‖ < 1000 * (64 * A + 1) := by
  by_contra hcontra
  rw [Filter.not_eventually] at hcontra
  apply hnot
  apply Sublevel.deep_coverage hA
  refine hcontra.mono fun n hn ↦ ?_
  push Not at hn
  exact hn

/-- **Nearby escape-opening obstruction on `¬Ample c`:**
For any `A > 0`, on `InfiniteReturns c ∧ ¬Ample c`, eventually whenever `‖dyn c (n + 1)‖ ≤ A`,
`¬Pushforward.Nearby.opens c n`. -/
public theorem nearby_opening_obstruction_of_not_ample {c : ℂ} {A : ℝ}
    (s : InfiniteReturns c) (hA : 0 < A) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → ¬Pushforward.Nearby.opens c n := by
  by_contra hcontra
  rw [Filter.not_eventually] at hcontra
  apply hnot
  apply Pushforward.Nearby.covered s hA
  refine hcontra.mono fun n hn ↦ ?_
  push Not at hn
  exact hn

/-- **Half-B unified four-way obstruction on `¬Ample c`:**
On `InfiniteReturns c ∧ (∀ η > 0, ∃ m, ‖dyn c m‖ < η) ∧ ¬Ample c`, for every `0 < A ≤ 1 / 28`,
there are infinitely many `n` with `‖dyn c (n + 1)‖ ≤ A` where simultaneously:
1. every `Pullback c 0 n r g` covering `c` satisfies `(r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78`,
2. every `InverseRadius c n R` satisfies the purely dynamical cancellation bound,
3. some `x ∈ Sublevel.piece c (n + 1) (32 * A)` and `i < n` satisfy
   `‖critical i x‖ * ‖dyn x n‖ < 1000 * (64 * A + 1)`, and
4. `¬Pushforward.Nearby.opens c n`. -/
public theorem low_halfB_quad_obstruction_of_not_ample {c : ℂ} {A : ℝ}
    (s : InfiniteReturns c) (hA : 0 < A) (hA28 : A ≤ 1 / 28)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hnot : ¬Ample c) :
    ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ A ∧
      (∀ r g, Pullback c 0 n r g → c ∈ g '' disk →
        (r - ‖critical n c‖) * ‖dyn c n‖ < 1 / 78 ∧ r * ‖dyn c n‖ < 1 / 32) ∧
      (∀ R : ℝ, InverseRadius c n R →
        (R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (weights c n) ^ 2) ∧
      (∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
        ‖critical i x‖ * ‖dyn x n‖ < 1000 * (64 * A + 1)) ∧
      ¬Pushforward.Nearby.opens c n := by
  have hfreq : ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A := by
    rw [Filter.frequently_atTop]
    intro N
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun i ↦ ‖dyn c i‖)
    have hSne : S.Nonempty := ⟨‖dyn c 0‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
    have hSpos : 0 < S.min' hSne := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact norm_pos_iff.mpr (s.nonzero i)
    let η : ℝ := min A (S.min' hSne)
    have hη : 0 < η := lt_min hA hSpos
    obtain ⟨m, hm⟩ := hinf η hη
    have hm_gt : N < m := by
      by_contra hle
      push Not at hle
      have hmem : ‖dyn c m‖ ∈ S :=
        Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
      have hmin : S.min' hSne ≤ ‖dyn c m‖ := Finset.min'_le S _ hmem
      have hηle : η ≤ S.min' hSne := min_le_right _ _
      linarith
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le N) hm_gt)) with
      ⟨n, rfl⟩
    exact ⟨n, Nat.lt_succ_iff.mp hm_gt, (hm.trans_le (min_le_left _ _)).le⟩
  have hall :
      ∀ᶠ n : ℕ in atTop,
        (‖dyn c (n + 1)‖ ≤ A → ∀ R : ℝ, InverseRadius c n R →
          (R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
            4096 * ‖critical n c‖ * (weights c n) ^ 2) ∧
        (‖dyn c (n + 1)‖ ≤ A → ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
          ‖critical i x‖ * ‖dyn x n‖ < 1000 * (64 * A + 1)) ∧
        (‖dyn c (n + 1)‖ ≤ A → ¬Pushforward.Nearby.opens c n) := by
    filter_upwards
      [inverseRadius_cancellation_of_not_ample s hA hnot,
       sublevel_earlier_return_of_not_ample hA hnot,
       nearby_opening_obstruction_of_not_ample s hA hnot] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine (hfreq.and_eventually hall).mono fun n ⟨hdyn, h1, h2, h3⟩ ↦ ?_
  exact ⟨hdyn,
    fun r g hp hcov ↦ pullback_margin_lt_of_small_dyn_succ s hp hcov (hdyn.trans hA28),
    h1 hdyn, h2 hdyn, h3 hdyn⟩

/-- **Conditional zero-area criterion (dynamical non-cancellation on `InverseRadius`):**
The set of `InfiniteReturns` parameters admitting some `L > 0` and infinitely many `n` with
`‖dyn c (n + 1)‖ ≤ L` and an `InverseRadius c n R` satisfying
`4096 * ‖critical n c‖ * (weights c n) ^ 2 < (R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2`
has planar Lebesgue measure zero. -/
public theorem infiniteReturns_dynamical_noncancellation_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ L : ℝ, 0 < L ∧ ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ L ∧ ∃ R : ℝ, InverseRadius c n R ∧
          4096 * ‖critical n c‖ * (weights c n) ^ 2 <
            (R - ‖critical n c‖) * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨s, L, hL, hfreq⟩
  refine ⟨s.exceptional_mem.1, ?_⟩
  by_contra hnot
  have hev := inverseRadius_cancellation_of_not_ample s hL hnot
  obtain ⟨n, ⟨hdyn, R, hinv, hgt⟩, hle⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge (hle hdyn R hinv) hgt

end
end MandelbrotArea.Periods
