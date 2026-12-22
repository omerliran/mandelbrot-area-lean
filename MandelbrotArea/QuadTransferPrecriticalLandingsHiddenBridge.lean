module

public import MandelbrotArea.QuadTransferProductCopyHiddenSingleBranchBridge
public import MandelbrotArea.DeepReturnNull

/-!
# Pass 81: Uniform Precritical Landings with Disk-Omitting Inverse Branches, Universal Derivative Lower Bounds, and Deep-Return/Contact Obstructions

Combines `PrecriticalLandingsBridge`, `RimReturnHidden.Missing.hidden`, and `DeepReturnNull`:

1. `infiniteReturns_missing_precritical_landing_with_hidden_inverse`: for every `B > 1`,
   there exists a universal `A > 0` such that every `InfiniteReturns c` parameter with
   `FullPull.Missing c` admits arbitrarily deep (`N < m`) and arbitrarily small (`0 < ‖z‖ < ε`)
   precritical points `z` simultaneously satisfying `(quad c)^[m] z = 0`,
   `‖deriv ((quad c)^[m]) z‖ ≤ A`, `∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖`, and an analytic
   `c`-omitting inverse branch `Hidden c m z (r * (‖z‖ / B))` on `ball 0 (r * (‖z‖ / B))`.
2. `hidden_inverse_deriv_lower_of_deriv_le`: any analytic inverse branch `G` from
   `Hidden c m z R` (`R > 0`) at a precritical point `z` with `‖deriv ((quad c)^[m]) z‖ ≤ A`
   (`A > 0`) satisfies the universal positive derivative lower bound `1 / A ≤ ‖deriv G 0‖`.
3. `coreExceptional_eventually_no_slow_contact`: for every `c ∈ coreExceptional`, `A > 0`,
   and `B ≥ 1`, eventually no `z` satisfies both `Ramified.Slow c z n A B` and `Ramified.Contact c z n`.
4. `coreExceptional_deep_deriv_gap_and_leap_obstructions`: simultaneous pointwise obstructions
   on every `InfiniteReturns c` parameter in `coreExceptional` (eventual `¬DeepReturn`,
   eventual `¬Leap` at bounded multiplier, and eventual polynomial derivative-gap ceiling).
5. `infiniteReturns_deep_deriv_gap_leap_contact_null`: unified zero-area elimination inside
   `InfiniteReturns` combining `deep_deriv_gap`, `Leap`, and `Slow ∧ Contact`.
6. `infiniteReturns_null_iff_core_synchronized_deep_and_thin`: exact reduction of
   `volume {c | InfiniteReturns c} = 0` to `coreExceptional ∩ Synchronized c A ∩ W.Thin`
   satisfying all deep-return, deep-gap, clearance, and leap obstructions.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferPrecriticalLandingsHiddenBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Ramified.Landing.FullPull

/-- **Simultaneous uniform precritical landings and disk-omitting analytic inverse branches:**
For every `B > 1`, there exists a universal `A > 0` such that every `InfiniteReturns c`
parameter with `Missing c` admits arbitrarily deep (`N < m`) and arbitrarily small
(`0 < ‖z‖ < ε`) precritical points `z` with `‖deriv ((quad c)^[m]) z‖ ≤ A`,
`∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖`, AND an analytic `c`-omitting inverse branch
`Hidden c m z (r * (‖z‖ / B))` on `ball 0 (r * (‖z‖ / B))`. -/
public theorem infiniteReturns_missing_precritical_landing_with_hidden_inverse
    {B : ℝ} (hB : 1 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℂ} {r : ℝ},
      Renorm.InfiniteReturns c → Missing c → 0 < r → r < 1 →
      ∀ (N : ℕ) {ε : ℝ}, 0 < ε →
        ∃ (z : ℂ) (m : ℕ), N < m ∧ 0 < ‖z‖ ∧ ‖z‖ < ε ∧
          (quad c)^[m] z = 0 ∧ ‖deriv ((quad c)^[m]) z‖ ≤ A ∧
          (∀ i < m, ‖z‖ ≤ B * ‖(quad c)^[i] z‖) ∧
          Hidden c m z (r * (‖z‖ / B)) := by
  obtain ⟨A, hA, hunif⟩ := precriticalLandings_uniform B hB
  refine ⟨A, hA, fun {c r} hinf hmiss hr0 hr1 N {ε} hε ↦ ?_⟩
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hcne : c ≠ 0 := hinf.no_center 0
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hcne
  obtain ⟨δ, hδpos, hhid⟩ := hmiss.hidden hinf one_pos hr0 hr1
  let ε' : ℝ := min ε (min (B * δ) (min (‖c‖ / 2) (B * Real.sqrt (‖c‖ / 2))))
  have hε' : 0 < ε' := by
    dsimp only [ε']
    exact lt_min hε (lt_min (mul_pos hBpos hδpos) (lt_min (half_pos hcpos)
      (mul_pos hBpos (Real.sqrt_pos.mpr (half_pos hcpos)))))
  obtain ⟨z, m, hm, hz0, hzε', hzero, hderiv, hcomp⟩ :=
    (hunif c hinf).unbounded_depth N hε'
  have hzε : ‖z‖ < ε := hzε'.trans_le (min_le_left _ _)
  have hzBδ : ‖z‖ < B * δ := hzε'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzc2 : ‖z‖ < ‖c‖ / 2 :=
    hzε'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzsq : ‖z‖ < B * Real.sqrt (‖c‖ / 2) :=
    hzε'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let L : ℝ := ‖z‖ / B
  have hLpos : 0 < L := div_pos hz0 hBpos
  have hLδ : L < δ := (div_lt_iff₀ hBpos).mpr (by simpa [mul_comm] using hzBδ)
  have hLcomp : ∀ j < m, L ≤ ‖(quad c)^[j] z‖ := fun j hj ↦
    (div_le_iff₀ hBpos).mpr (by simpa [mul_comm] using hcomp j hj)
  have hLle_sqrt : L ≤ Real.sqrt (‖c‖ / 2) :=
    (div_le_iff₀ hBpos).mpr (by simpa [mul_comm] using hzsq.le)
  have hLsq : 1 * L ^ 2 ≤ dist z c := by
    have h1 : L ^ 2 ≤ ‖c‖ / 2 := by
      calc
        L ^ 2 ≤ (Real.sqrt (‖c‖ / 2)) ^ 2 := pow_le_pow_left₀ hLpos.le hLle_sqrt 2
        _ = ‖c‖ / 2 := Real.sq_sqrt (half_pos hcpos).le
    have h2 : ‖c‖ - ‖z‖ ≤ dist z c := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le c z
    linarith
  exact ⟨z, m, hm, hz0, hzε, hzero, hderiv, hcomp, hhid hLpos hLδ hzero hLcomp hLsq⟩

/-- **Universal positive derivative lower bound for `Hidden` inverse branches:**
Whenever `G` is an analytic inverse branch of `(quad c)^[m]` on `ball 0 R` (`R > 0`)
with `G 0 = z` and `‖deriv ((quad c)^[m]) z‖ ≤ A` (`A > 0`), we have `1 / A ≤ ‖deriv G 0‖`. -/
public theorem hidden_inverse_deriv_lower_of_deriv_le {c z : ℂ} {m : ℕ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hhid : Hidden c m z R) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧ G 0 = z ∧
      (∀ w ∈ ball 0 R, (quad c)^[m] (G w) = w ∧ G w ≠ c) ∧
      1 / A ≤ ‖deriv G 0‖ := by
  obtain ⟨G, hGa, hG0, hGspec⟩ := hhid
  refine ⟨G, hGa, hG0, hGspec, ?_⟩
  have hdiffG : DifferentiableAt ℂ G 0 := (hGa 0 (mem_ball_self hR)).differentiableAt
  have hdiffQ : DifferentiableAt ℂ ((quad c)^[m]) (G 0) :=
    ((show Differentiable ℂ (quad c) from fun w ↦ (quad_deriv c w).differentiableAt).iterate m) (G 0)
  have hev : ((quad c)^[m] ∘ G) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw
    exact (hGspec w hw).1
  have hcomp : deriv ((quad c)^[m] ∘ G) 0 = 1 := by
    simp [hev.deriv_eq]
  have hchain : deriv ((quad c)^[m]) z * deriv G 0 = 1 := by
    have hc := deriv_comp (0 : ℂ) hdiffQ hdiffG
    rw [hG0] at hc
    exact hc.symm.trans hcomp
  have hnorm : ‖deriv ((quad c)^[m]) z‖ * ‖deriv G 0‖ = 1 := by
    rw [← norm_mul, hchain, norm_one]
  rw [div_le_iff₀ hA]
  have h1 : ‖deriv ((quad c)^[m]) z‖ * ‖deriv G 0‖ ≤ A * ‖deriv G 0‖ :=
    mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
  linarith

/-- **Pointwise `Slow ∧ Contact` exclusion on `coreExceptional`:**
For every `c ∈ coreExceptional`, `A > 0`, and `B ≥ 1`, eventually no `z` satisfies
both `Ramified.Slow c z n A B` and `Ramified.Contact c z n`. -/
public theorem coreExceptional_eventually_no_slow_contact {c : ℂ} {A B : ℝ}
    (hc : c ∈ coreExceptional) (hA : 0 < A) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ¬ (Ramified.Slow c z n A B ∧ Ramified.Contact c z n) := by
  have hnot : ¬ ∃ᶠ n : ℕ in atTop, ∃ z : ℂ, Ramified.Slow c z n A B ∧ Ramified.Contact c z n := by
    intro hfreq
    exact hc.2.2.2.2.2.2 (Ramified.criterion hc.1.2 hA hB hfreq)
  filter_upwards [Filter.not_frequently.mp hnot] with n hn z hz
  exact hn ⟨z, hz⟩

/-- **Simultaneous deep-return, ring-leap, and polynomial derivative-gap obstructions on `coreExceptional`:**
Every `InfiniteReturns c` parameter in `coreExceptional` eventually violates `DeepReturn`,
`Pushforward.Rings.Leap` at bounded multiplier, and the polynomial derivative-gap inequality. -/
public theorem coreExceptional_deep_deriv_gap_and_leap_obstructions {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∀ᶠ n : ℕ in atTop, ¬ DeepReturn c n) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ¬ Pushforward.Rings.Leap c n) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
        R * ‖deriv (critical n) c‖ ^ 2 ≤
          4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8) := by
  have hna : ¬ Ample c := hc.2.2.2.2.2.2
  refine ⟨nonAmple_deep_return_obstruction hna, ?_, ?_⟩
  · intro L hL
    have hnot := Filter.not_frequently.mp fun h ↦ hna (Pushforward.Rings.coverage hinf hL h)
    filter_upwards [hnot] with n hn hbound hleap
    exact hn ⟨hbound, hleap⟩
  · intro L hL
    have hnot := Filter.not_frequently.mp fun h ↦
      hna (ample_of_frequently_deep_deriv_gap hinf hL h)
    filter_upwards [hnot] with n hn hbound R hR hgap
    exact le_of_not_gt fun hlt ↦ hn ⟨hbound, R, hR, hgap, hlt⟩

/-- **Unified zero-area elimination of `deep_deriv_gap`, `Leap`, and `Slow ∧ Contact` inside `InfiniteReturns`:** -/
public theorem infiniteReturns_deep_deriv_gap_leap_contact_null {A B : ℝ}
    (hA : 0 < A) (hB : 1 ≤ B) :
    volume ({c : ℂ | Renorm.InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
          4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8 <
            R * ‖deriv (critical n) c‖ ^ 2} ∪
      {c : ℂ | Renorm.InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
        ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧ Pushforward.Rings.Leap c n} ∪
      {c : ℂ | Renorm.InfiniteReturns c ∧
        ∃ᶠ n in atTop, ∃ z, Ramified.Slow c z n A B ∧ Ramified.Contact c z n}) = 0 :=
  measure_union_null
    (measure_union_null infiniteReturns_deep_deriv_gap_null infiniteReturns_leap_null)
    (infiniteReturns_contact_null hA hB)

/-- **Exact reduction of `volume {InfiniteReturns} = 0` to `coreExceptional ∩ Synchronized c A ∩ W.Thin`:**
For any `W : Periods.Neighborhoods`, there exists a universal `A > 0` such that
`volume {InfiniteReturns} = 0` iff the core-exceptional synchronized `W.Thin` locus
satisfying the deep-return, leap, and polynomial derivative-gap obstructions has volume `0`. -/
public theorem infiniteReturns_null_iff_core_synchronized_deep_and_thin
    (W : Periods.Neighborhoods) :
    ∃ A : ℝ, 0 < A ∧
      (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
        volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ coreExceptional ∧
          Ramified.Landing.Synchronized c A ∧ W.Thin c ∧
          (∀ᶠ n : ℕ in atTop, ¬ DeepReturn c n) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ¬ Pushforward.Rings.Leap c n) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
              R * ‖deriv (critical n) c‖ ^ 2 ≤
                4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8)} = 0) := by
  obtain ⟨A, hA, hsync⟩ := Ramified.Landing.FullPull.Gap.RigidReturn.Factor.synchronized
  refine ⟨A, hA, ?_⟩
  have heq : volume {c : ℂ | Renorm.InfiniteReturns c} =
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ coreExceptional ∧
        Ramified.Landing.Synchronized c A ∧ W.Thin c ∧
        (∀ᶠ n : ℕ in atTop, ¬ DeepReturn c n) ∧
        (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
          ¬ Pushforward.Rings.Leap c n) ∧
        (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
          ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
            R * ‖deriv (critical n) c‖ ^ 2 ≤
              4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8)} := by
    rw [(QuadTransferRenormCoverTowerBridge.infiniteReturns_volume_eq_core_thin_and_linearCover_criterion W).1]
    apply congrArg volume
    ext c
    constructor
    · rintro ⟨hinf, hcore, hthin⟩
      obtain ⟨h1, h2, h3⟩ := coreExceptional_deep_deriv_gap_and_leap_obstructions hinf hcore
      exact ⟨hinf, hcore, hsync c hinf hcore.2.2.2.2.2.2, hthin, h1, h2, h3⟩
    · rintro ⟨hinf, hcore, _, hthin, _⟩
      exact ⟨hinf, hcore, hthin⟩
  rw [heq]

end
end MandelbrotArea.Periods.QuadTransferPrecriticalLandingsHiddenBridge
