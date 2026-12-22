module

public import MandelbrotArea.QuadTransferShellStripCircuitBridge
public import MandelbrotArea.RimReturnGapLocalCoverage
public import MandelbrotArea.LocalCubicTargetAlternative
public import MandelbrotArea.RamifiedDichotomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cross-Obstruction Low-vs-Gain Clash & LocalCubic Initial-or-Repeat Bridges (Pass 43)

This module proves a direct cross-obstruction clash between `Low c C (n + 1)`
(`CubicRecord.Low`) and `RimReturnGapLocalCoverage.relative`, plus parameter-eliminated
`LocalCubic.Target` and `RamifiedDichotomy` bridges:

1. **Direct Cross-Obstruction Clash (`Low c C (n + 1)` vs `RimReturnGapLocalCoverage.relative`):**
   - `low_small_dyn_forces_gain_small_of_not_ample`: on `c ∈ exceptional ∧ ¬Ample c`, for every
     `C ≥ 1` and `ε > 0`, there exists `δ > 0` such that eventually for ALL `n`,
     `Low c C (n + 1) → ‖dyn c (n + 1)‖ ≤ δ → Contacts.gain c n < ε`.
   - `low_implies_gain_small_of_inf_dyn_zero_of_not_ample`: when `∀ η > 0, ∃ m, ‖dyn c m‖ < η`,
     `δ` disappears completely: eventually `Low c C (n + 1) → Contacts.gain c n < ε`.
   - `infiniteReturns_low_small_dyn_large_gain_null` & `infiniteReturns_inf_dyn_zero_low_large_gain_null`:
     two planar zero-area criteria.
2. **`Flat, α, B`-Free `LocalCubic.Target` Dichotomy (`LocalCubicTargetAlternative`):**
   - `local_cubic_target_initial_or_repeat_of_not_ample`: fuses `LocalCubic.Target.alternative`
     and `Flat.repeat_at` to prove eventually at every `‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n`
     scale: `LocalCubic.Target.Initial c n q ε ∨ LocalCubic.Target.Repeat c n q ε`.
   - `infiniteReturns_local_cubic_neither_initial_nor_repeat_null`: planar zero-area criterion.
3. **Ramified Late-Pair Zero-Area Criterion & Master Pass 43 Fusion:**
   - `infiniteReturns_ramified_late_not_pair_null` (`RamifiedDichotomy.late`).
   - `pass43_master_not_ample_bundle`: fuses the Low-vs-Gain clash, `Initial ∨ Repeat`, and
     `pass42_master_not_ample_bundle`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Renorm.Recurrence
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.ClusterPath

/-! ### 1. Direct Cross-Obstruction Clash: `Low c C (n + 1)` vs `RimReturnGapLocalCoverage.relative` -/

/-- Direct cross-obstruction clash: on `c ∈ exceptional ∧ ¬Ample c`, `Low c C (n + 1)`
contradicts the `∃ i < n + 1, C * ‖dyn c i‖ < ‖dyn c (n + 1)‖` output of
`Ramified.Landing.FullPull.Gap.Local.relative`, forcing `Contacts.gain c n < ε` at every
sufficiently large `Low c C (n + 1)` scale with `‖dyn c (n + 1)‖ ≤ δ`. -/
public theorem low_small_dyn_forces_gain_small_of_not_ample
    {c : ℂ} {C ε : ℝ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      Low c C (n + 1) → ‖dyn c (n + 1)‖ ≤ δ → Contacts.gain c n < ε := by
  obtain ⟨δ, hδ, hRel⟩ :=
    Ramified.Landing.FullPull.Gap.Local.relative hexc hnotA hC hε zero_lt_one
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hRel] with n hR hLow hDyn
  by_contra hge
  obtain ⟨i, hi, hlt, _⟩ := hR hDyn (not_lt.mp hge)
  exact hlt.not_ge (hLow i (Nat.le_of_lt hi))

/-- When `inf_m ‖dyn c m‖ = 0` (`∀ η > 0, ∃ m, ‖dyn c m‖ < η`), `δ` disappears completely from
`low_small_dyn_forces_gain_small_of_not_ample`: on `c ∈ exceptional ∧ ¬Ample c`, eventually
every `Low c C (n + 1)` scale satisfies `Contacts.gain c n < ε`. -/
public theorem low_implies_gain_small_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C ε : ℝ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) (hC : 1 ≤ C) (hε : 0 < ε)
    (hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) → Contacts.gain c n < ε := by
  obtain ⟨δ, hδ, hEv⟩ := low_small_dyn_forces_gain_small_of_not_ample hexc hnotA hC hε
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨m, hm⟩ := hinf0 (δ / C) (div_pos hδ hCpos)
  filter_upwards [hEv, eventually_ge_atTop m] with n hN hnm hLow
  have hDyn : ‖dyn c (n + 1)‖ ≤ δ := by
    have h1 : ‖dyn c (n + 1)‖ ≤ C * ‖dyn c m‖ := hLow m (by omega)
    have h2 : C * ‖dyn c m‖ < δ := (lt_div_iff₀' hCpos).mp hm
    linarith
  exact hN hLow hDyn

/-- Planar zero-area criterion for `InfiniteReturns c` with arbitrarily small `δ > 0` scales
where `Low c C (n + 1) ∧ ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n` occurs infinitely often. -/
public theorem infiniteReturns_low_small_dyn_large_gain_null
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
        Low c C (n + 1) ∧ ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨δ, hδ, hEv⟩ :=
    low_small_dyn_forces_gain_small_of_not_ample hc.1.exceptional_mem hna hC hε
  obtain ⟨n, ⟨hLow, hDyn, hGain⟩, hN⟩ := ((hc.2 δ hδ).and_eventually hEv).exists
  exact hGain.not_gt (hN hLow hDyn)

/-- `δ`-free planar zero-area criterion for `InfiniteReturns c` with `inf_m ‖dyn c m‖ = 0`
having `Low c C (n + 1) ∧ ε ≤ Contacts.gain c n` infinitely often. -/
public theorem infiniteReturns_inf_dyn_zero_low_large_gain_null
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧ ε ≤ Contacts.gain c n} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hEv :=
    low_implies_gain_small_of_inf_dyn_zero_of_not_ample hc.1.exceptional_mem hna hC hε hc.2.1
  obtain ⟨n, ⟨hLow, hGain⟩, hN⟩ := (hc.2.2.and_eventually hEv).exists
  exact hGain.not_gt (hN hLow)

/-! ### 2. `Flat, α, B`-Free `LocalCubic.Target` Dichotomy -/

/-- Fuses `LocalCubic.Target.alternative` and `LocalCubic.Target.Flat.repeat_at` to eliminate
`Flat`, `α`, and `B`: on `c ∈ exceptional ∧ ¬Ample c`, for any `δ, A > 0`, `q > 0`, and
`0 < ε ≤ 1`, eventually at every `‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n` scale,
`LocalCubic.Target.Initial c n q ε ∨ LocalCubic.Target.Repeat c n q ε`. -/
public theorem local_cubic_target_initial_or_repeat_of_not_ample
    {c : ℂ} {δ A ε : ℝ} {q : ℕ}
    (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hδ : 0 < δ) (hA : 0 < A) (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
      LocalCubic.Target.Initial c n q ε ∨ LocalCubic.Target.Repeat c n q ε := by
  let B : ℝ := max 1 (2 / ε)
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let α : ℝ := ε / (16384 * B)
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / 2 := by
    have hdenom : 2 * ε ≤ 16384 * B := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hεeq : 16384 * B * α ≤ ε := by
    dsimp only [α]
    have h1 : 16384 * B * (ε / (16384 * B)) = ε := by field_simp [hBpos.ne']
    linarith
  have hαle : α ≤ ε := by
    dsimp only [α]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hBε : 1 < B * ε := by
    have h2 : 2 / ε ≤ B := le_max_right _ _
    have h3 : 2 ≤ B * ε := (div_le_iff₀ hε0).mp h2
    linarith
  filter_upwards
    [LocalCubic.Target.alternative hexc hnotA hδ hA hq hB hα0 hα1 hεeq] with n hAlt hDyn hGain
  rcases hAlt hDyn hGain with hInit | ⟨k, hqk, hFlat⟩
  · exact Or.inl hInit
  · exact Or.inr (hFlat.repeat_at hexc.2 hqk hB hαle hBε)

/-- Planar zero-area criterion for `InfiniteReturns c` failing
`LocalCubic.Target.Initial c n q ε ∨ LocalCubic.Target.Repeat c n q ε` infinitely often. -/
public theorem infiniteReturns_local_cubic_neither_initial_nor_repeat_null
    {δ A ε : ℝ} {q : ℕ} (hδ : 0 < δ) (hA : 0 < A) (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
        ¬LocalCubic.Target.Initial c n q ε ∧ ¬LocalCubic.Target.Repeat c n q ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hni, hnr⟩, hEv⟩ :=
    (hc.2.and_eventually
      (local_cubic_target_initial_or_repeat_of_not_ample
        hc.1.exceptional_mem hna hδ hA hq hε0 hε1)).exists
  rcases hEv hDyn hGain with hi | hr
  · exact hni hi
  · exact hnr hr

/-! ### 3. Ramified Late-Pair Criterion & Master Pass 43 Fusion -/

/-- Planar zero-area criterion from `Ramified.late`: the set of `InfiniteReturns c` with
arbitrarily small `z` (`0 < n`, `‖z‖ < δ`, `Slow c z n A B`) failing `Ramified.Pair c z n N ε`
has zero planar area. -/
public theorem infiniteReturns_ramified_late_not_pair_null
    {N : ℕ} {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (z : ℂ),
        0 < n ∧ ‖z‖ < δ ∧ Ramified.Slow c z n A B ∧ ¬Ramified.Pair c z n N ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨δ, hδ, hLate⟩ := Ramified.late hc.1 hna N hA hB hε
  obtain ⟨n, z, hn, hz, hSlow, hNotP⟩ := hc.2 δ hδ
  exact hNotP (hLate hn hz hSlow)

/-- Master Pass 43 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: fuses
(1) the direct `Low c A (n + 1)` vs `RimReturnGapLocalCoverage.relative` clash,
(2) the `Flat, α, B`-free `LocalCubic.Target.Initial ∨ Repeat` dichotomy, and
(3) `pass42_master_not_ample_bundle`. -/
public theorem pass43_master_not_ample_bundle
    {j q q_op q_lc N m_circ : ℕ}
    {A A_lay A_hor B_sh B_st B_circ B_pp A_pp B_pref B_ray B_ts B_bar t
      δ_wp A_wp T_op δ_tw ε_lc δ η ε : ℝ}
    (hA : 1 ≤ A) (hAlay : 0 ≤ A_lay) (hAhor : 1 ≤ A_hor) (hBsh : 0 < B_sh)
    (hBcirc : 1 ≤ B_circ) (hBpp : 1 ≤ B_pp) (hApp : 1 ≤ A_pp) (hBpref : 0 < B_pref)
    (hBray : 1 ≤ B_ray) (hBts : 1 ≤ B_ts) (hBbar : 0 < B_bar) (ht : 0 < t)
    (hδwp : 0 < δ_wp) (hAwp : 0 < A_wp) (hTop : 1 ≤ T_op) (hqop : 0 < q_op) (hqlc : 0 < q_lc)
    (hδtw0 : 0 < δ_tw) (hδtw1 : δ_tw ≤ 1) (hεlc0 : 0 < ε_lc) (hεlc1 : ε_lc ≤ 1)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hN : 0 < N) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      (∃ δ_low : ℝ, 0 < δ_low ∧ ∀ᶠ n : ℕ in atTop,
        Low c A (n + 1) → ‖dyn c (n + 1)‖ ≤ δ_low → Contacts.gain c n < δ_wp) ∧
      (∀ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A → δ_wp ≤ Contacts.gain c n →
          LocalCubic.Target.Initial c n q_lc ε_lc ∨ LocalCubic.Target.Repeat c n q_lc ε_lc) ∧
      (∃ δ_ang : ℝ, 0 < δ_ang ∧ ∀ n, Low c A n → ∀ D, D ≤ δ_ang → ∀ R, D ≤ R →
        ∀ J, J ⊆ Surgery.Circuit.near c n D → J.Nonempty →
          64 * (N : ℝ) ^ 3 * Surgery.Energy.costSum c A n R D J ≤
            (Surgery.Layer.mass n J) ^ 2 →
          ∀ x : ℂ, ‖x‖ = 1 →
            Surgery.Layer.mass n J < 32 * (N : ℝ) * Surgery.Angular.cellMass c n D J N x) := by
  obtain ⟨B, hB, hP42⟩ :=
    pass42_master_not_ample_bundle (j := j) (q := q) (q_op := q_op) (N := N) (m_circ := m_circ)
      (B_st := B_st) hA hAlay hAhor hBsh hBcirc hBpp hApp hBpref hBray hBts hBbar ht
      hδwp hAwp hTop hqop hδtw0 hδtw1 hδ hη0 hη1 hε hN
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  exact ⟨low_small_dyn_forces_gain_small_of_not_ample hinf.exceptional_mem hnotA hA hδwp,
         local_cubic_target_initial_or_repeat_of_not_ample
           hinf.exceptional_mem hnotA hδwp hApos hqlc hεlc0 hεlc1,
         (hP42 hinf hnotA).1⟩

end
end MandelbrotArea.Periods
