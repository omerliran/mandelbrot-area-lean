module

public import MandelbrotArea.QuadTransferFenceBridge
public import MandelbrotArea.RimReturnGapSweepShielded
public import MandelbrotArea.RimReturnGapDebitCollapse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local-Scale Energy-Explosion Criteria, Shielded-Sample Rigidity, Swept-Annulus Pinning, and Debit Collapse

This module bridges four prebuilt dynamical-transfer mechanisms (`RimReturnGapLocalCoverage`,
`RescaleShieldSamples`, `RimReturnGapSweepShielded`, and `RimReturnGapDebitCollapse`) directly
into the `QuadTransfer` energy/duality framework (`QuadTransferFenceBridge`):

1. **`Local.Scaled` and `Local.relative` ↔ `Weight.term` / `Weight.energy`**:
   - At any `Local.Scaled c (k + 1) A K` scale, every earlier return `i < k` inside the comparison
     disk `dist (critical (i + 1) c) (critical (k + 1) c) ≤ K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖`
     (in particular, every `i < k` with `‖critical i c‖ ≤ R * ‖critical k c‖` and
     `R ^ 2 + 1 ≤ K * ‖dyn c (k + 1)‖`) obeys the upper bound
     `Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2`.
   - Conversely, via `Local.relative`, for every `c ∈ exceptional` with `¬Ample c` and every
     `M > 0`, `ε > 0`, `R > 0`, there exists `δ > 0` such that eventually whenever
     `‖dyn c (n + 1)‖ ≤ δ` and `ε ≤ Contacts.gain c n`, there exists `j < n` with
     `‖critical j c‖ ^ 2 ≤ (R + 1) * ‖critical n c‖ ^ 2` and
     `M < ‖dyn c (n + 1)‖ * Weight.term c n j ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`.
   - Contrapositively, this yields a new **zero-area criterion** requiring neither `Shielded`,
     `Guided`, `Subexponential`, nor `Contacts.Deep`: any `InfiniteReturns` parameter with
     `∃ M > 0, ε > 0`, such that for every `δ > 0`, infinitely often
     `‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧ ‖dyn c (n + 1)‖ * Weight.energy c n ≤ M`,
     is `Ample c` (planar measure `0`).

2. **Unconditional `Span.shielded_samples` rigidity on `¬Ample c`**:
   Combining `RescaleShieldSamples.Span.shielded_samples`, `Local.quiet_scaled`, `Span.length`,
   and `weightEnergy_ge_of_shielded`, there is a universal `A ≥ 2` such that for every `δ > 0`
   and `ε > 0`, there exist universal `K ≥ 1`, `B ≥ 1`, `ε' > 0`, `A' ≥ 1` such that for every
   `c` with `InfiniteReturns c` and `¬Ample c`, infinitely often in `k : ℕ`:
   `‖critical k c‖ < ε`, `‖dyn c (k + 1)‖ ≤ A`, `Local.Scaled c (k + 1) A K`, `Shielded c k B`,
   `Contacts.gain c k < ε`, `Contacts.gain c (k + 1) < ε`, the logarithmic proximity-drop barrier
   `proximity c k < (1 + δ) * proximity c (k + 1 + m)` holds for all `6 ^ m * ‖critical k c‖ ≤ ε'`,
   and `(∑ i ∈ Finset.range k, (‖critical k c‖ / ‖critical i c‖) ^ 4) / (4 * A') ≤ Weight.energy c k`.

3. **Two-sided uniform pinning in `RigidReturn.Sweep.shielded` annuli**:
   At every shielded return `Shielded c n B` (`B ≥ 1`, `InfiniteReturns c`) and every `T ≥ 2`,
   there exist universal `d > 0`, `ε > 0`, `A ≥ 1` and `z ∈ [T + d, 2 * T]` such that EVERY
   earlier visit `j < n` in the swept annulus
   `(z - d) * ‖critical n c‖ < dist (critical j c) (critical n c) ≤ z * ‖critical n c‖`
   satisfies the uniform parameter-free two-sided bounds
   - `1 / (4 * A * (2 * T + 1) ^ 4) ≤ Weight.term c n j ≤ 1 / (2 * ε * (T - 1) ^ 3)`,
   - `ε / (2 * (2 * T + 1)) ≤ ‖critical n c‖ ^ 2 * FoldScale.rate c j ≤ A`,
   yielding explicit cardinality bounds on swept-annulus visits via both `Weight.energy c n`
   and the fold-rate sum.

4. **`ProjectionRate.collapse` precritical diameter collapse at `Guided` scales**:
   At any `Guided c N k B τ` scale with a return-free window
   `∀ i < k, k - i ≤ m → T * ‖critical k c‖ < ‖critical i c‖`, all precritical points of depth
   `< m` in `closedBall c (C * ‖critical k c‖ ^ 2)` collapse to diameter `< ε * ‖critical k c‖ ^ 2`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale
open MandelbrotArea.Univalent

/-! ### 1. `Local.Scaled` and `Local.relative` ↔ `Weight.term` / `Weight.energy` -/

/-- Under `Local.Scaled c (k + 1) A K`, every earlier return `i < k` whose next iterate lies
inside the `K`-comparison disk around `critical (k + 1) c` has its `Weight.term c k i` bounded
above by `(A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2`. -/
public lemma weightTerm_le_of_local_scaled {c : ℂ} {k i : ℕ} {A K : ℝ}
    (hna : c ∉ attracting) (hS : Local.Scaled c (k + 1) A K) (hi : i < k)
    (hd : dist (critical (i + 1) c) (critical (k + 1) c) ≤
      K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖) :
    Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 := by
  have hd' : dist (critical (i + 1) c) (critical (k + 1) c) ≤
      K * dist (critical (k + 1) c) c * ‖dyn c (k + 1)‖ := by
    rwa [square_distance]
  have hdyn : ‖dyn c (k + 1)‖ ≤ A * ‖dyn c (i + 1)‖ := hS (i + 1) (by omega) hd'
  have hdi1 : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (i + 1))
  have hdk1 : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (k + 1))
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hinv : (‖dyn c (i + 1)‖)⁻¹ ≤ A / ‖dyn c (k + 1)‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hdi1 hdk1]
    linarith
  unfold Weight.term
  rw [div_pow, show ‖critical k c‖ ^ 2 / ‖critical i c‖ ^ 2 / ‖dyn c (i + 1)‖ =
      (‖dyn c (i + 1)‖)⁻¹ * (‖critical k c‖ ^ 2 / ‖critical i c‖ ^ 2) by ring]
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

/-- Convenient near-return specialization of `weightTerm_le_of_local_scaled`: if `i < k` with
`‖critical i c‖ ≤ R * ‖critical k c‖` and `R ^ 2 + 1 ≤ K * ‖dyn c (k + 1)‖`, then
`Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2`. -/
public lemma weightTerm_le_of_local_scaled_near {c : ℂ} {k i : ℕ} {A K R : ℝ}
    (hna : c ∉ attracting) (hS : Local.Scaled c (k + 1) A K)
    (hik : i < k) (hci_le : ‖critical i c‖ ≤ R * ‖critical k c‖)
    (hRK : R ^ 2 + 1 ≤ K * ‖dyn c (k + 1)‖) :
    Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 := by
  have hsq : ‖critical i c‖ ^ 2 ≤ R ^ 2 * ‖critical k c‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hci_le 2
    rwa [mul_pow] at h
  have htri : dist (critical (i + 1) c) (critical (k + 1) c) ≤
      ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by
    calc dist (critical (i + 1) c) (critical (k + 1) c)
        ≤ dist (critical (i + 1) c) c + dist c (critical (k + 1) c) := dist_triangle _ _ _
      _ = dist (critical (i + 1) c) c + dist (critical (k + 1) c) c := by rw [dist_comm c]
      _ = ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by rw [square_distance, square_distance]
  have hd : dist (critical (i + 1) c) (critical (k + 1) c) ≤
      K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
    calc dist (critical (i + 1) c) (critical (k + 1) c)
        ≤ ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := htri
      _ ≤ (R ^ 2 + 1) * ‖critical k c‖ ^ 2 := by nlinarith
      _ ≤ (K * ‖dyn c (k + 1)‖) * ‖critical k c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hRK (sq_nonneg _)
      _ = K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by ring
  exact weightTerm_le_of_local_scaled hna hS hik hd

/-- Unbounded `‖dyn c (n + 1)‖ * Weight.energy c n` explosion on `¬Ample c` at small-derivative
gain scales: for every `c ∈ exceptional` with `¬Ample c` and every `M > 0`, `ε > 0`, `R > 0`,
there exists `δ > 0` such that eventually whenever `‖dyn c (n + 1)‖ ≤ δ` and
`ε ≤ Contacts.gain c n`, there exists an earlier return `j < n` with
`‖critical j c‖ ^ 2 ≤ (R + 1) * ‖critical n c‖ ^ 2` and
`M < ‖dyn c (n + 1)‖ * Weight.term c n j ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem dyn_mul_weightEnergy_gt_of_not_ample_of_small_dyn {c : ℂ}
    (hex : c ∈ exceptional) (hnot : ¬Ample c)
    {M ε R : ℝ} (hM : 0 < M) (hε : 0 < ε) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ δ → ε ≤ Contacts.gain c n →
      ∃ j < n, ‖critical j c‖ ^ 2 ≤ (R + 1) * ‖critical n c‖ ^ 2 ∧
        M < ‖dyn c (n + 1)‖ * Weight.term c n j ∧
        M < ‖dyn c (n + 1)‖ * Weight.energy c n := by
  let A : ℝ := max 1 (M * (R + 1))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAM : M * (R + 1) ≤ A := le_max_right _ _
  obtain ⟨δ₀, hδ₀, hrel⟩ := Local.relative hex hnot hA1 hε hR
  refine ⟨min δ₀ A, lt_min hδ₀ (by linarith), ?_⟩
  filter_upwards [hrel] with n hn hdyn hgain
  have hdyn₀ : ‖dyn c (n + 1)‖ ≤ δ₀ := hdyn.trans (min_le_left _ _)
  have hdynA : ‖dyn c (n + 1)‖ ≤ A := hdyn.trans (min_le_right _ _)
  obtain ⟨i, hilt, hAdyn, hdist⟩ := hn hdyn₀ hgain
  have hi_ne : i ≠ 0 := by
    intro h0
    subst h0
    have hdyn0 : ‖dyn c 0‖ = 1 := by simp [dyn, orbit]
    rw [hdyn0, mul_one] at hAdyn
    linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
  have hjn : j < n := by omega
  have hsq : ‖critical j c‖ ^ 2 ≤ (R + 1) * ‖critical n c‖ ^ 2 := by
    have htri : dist (critical (j + 1) c) c ≤
        dist (critical (j + 1) c) (critical (n + 1) c) + dist (critical (n + 1) c) c :=
      dist_triangle _ _ _
    rw [square_distance, square_distance] at htri
    linarith
  have hcj_pos : 0 < ‖critical j c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero hex.2 j))
  have hdj1_pos : 0 < ‖dyn c (j + 1)‖ :=
    norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hex.2 (j + 1))
  have hcn_pos : 0 < ‖critical n c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero hex.2 n))
  have hterm : M < ‖dyn c (n + 1)‖ * Weight.term c n j := by
    unfold Weight.term
    have hprod_pos : 0 < ‖critical j c‖ ^ 2 * ‖dyn c (j + 1)‖ := mul_pos hcj_pos hdj1_pos
    rw [div_pow, show ‖dyn c (n + 1)‖ * (‖critical n c‖ ^ 2 / ‖critical j c‖ ^ 2 / ‖dyn c (j + 1)‖) =
        (‖dyn c (n + 1)‖ * ‖critical n c‖ ^ 2) / (‖critical j c‖ ^ 2 * ‖dyn c (j + 1)‖) by ring]
    rw [lt_div_iff₀ hprod_pos]
    have h1 : M * ‖critical j c‖ ^ 2 ≤ M * ((R + 1) * ‖critical n c‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq hM.le
    have h2 : M * ((R + 1) * ‖critical n c‖ ^ 2) ≤ A * ‖critical n c‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hAM hcn_pos.le
      linarith
    have h3 : A * ‖dyn c (j + 1)‖ * ‖critical n c‖ ^ 2 <
        ‖dyn c (n + 1)‖ * ‖critical n c‖ ^ 2 :=
      mul_lt_mul_of_pos_right hAdyn hcn_pos
    have h4 : M * (‖critical j c‖ ^ 2 * ‖dyn c (j + 1)‖) ≤
        A * ‖dyn c (j + 1)‖ * ‖critical n c‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (h1.trans h2) hdj1_pos.le
      linarith
    linarith
  have hle_energy : Weight.term c n j ≤ Weight.energy c n := by
    unfold Weight.energy
    exact Finset.single_le_sum (fun m _ ↦ (weightTerm_pos_of_not_attracting hex.2 n m).le)
      (Finset.mem_range.mpr hjn)
  have hdn1_nonneg : 0 ≤ ‖dyn c (n + 1)‖ := norm_nonneg _
  exact ⟨j, hjn, hsq, hterm, hterm.trans_le (mul_le_mul_of_nonneg_left hle_energy hdn1_nonneg)⟩

/-- Zero-area `Ample` criterion requiring neither `Shielded`, `Guided`, `Subexponential`, nor
`Contacts.Deep`: if `c ∈ exceptional` admits `M > 0`, `ε > 0` such that arbitrarily small
derivatives `‖dyn c (n + 1)‖ ≤ δ` with `ε ≤ Contacts.gain c n` occur infinitely often with
`‖dyn c (n + 1)‖ * Weight.energy c n ≤ M`, then `Ample c`. -/
public theorem ample_of_small_dyn_gain_bounded_dyn_mul_weightEnergy {c : ℂ}
    (hex : c ∈ exceptional) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
        ‖dyn c (n + 1)‖ * Weight.energy c n ≤ M) : Ample c := by
  by_contra hnot
  obtain ⟨δ, hδ, hev⟩ := dyn_mul_weightEnergy_gt_of_not_ample_of_small_dyn hex hnot hM hε one_pos
  obtain ⟨n, ⟨hdyn, hgain, hbd⟩, hn⟩ := ((hfreq δ hδ).and_eventually hev).exists
  obtain ⟨_, _, _, _, hgt⟩ := hn hdyn hgain
  exact hbd.not_gt hgt

/-- Planar measure zero for `InfiniteReturns` parameters satisfying the small-derivative
bounded-`‖dyn c (n + 1)‖ * Weight.energy c n` criterion. -/
public theorem infiniteReturns_small_dyn_gain_bounded_dyn_mul_weightEnergy_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ M ε : ℝ, 0 < M ∧ 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
          ‖dyn c (n + 1)‖ * Weight.energy c n ≤ M} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, M, ε, hM, hε, hfreq⟩ ↦ ?_) infiniteReturns_ample_null
  exact ⟨hinf, ample_of_small_dyn_gain_bounded_dyn_mul_weightEnergy hinf.exceptional_mem hM hε hfreq⟩

/-! ### 2. Unconditional `Span.shielded_samples` rigidity on `¬Ample c` -/

/-- Unconditional `Span.shielded_samples` rigidity on `¬Ample c`: there is a universal `A ≥ 2`
such that for every `δ > 0` and `ε > 0`, there exist universal `K ≥ 1`, `B ≥ 1`, `ε' > 0`,
`A' ≥ 1` such that for every `InfiniteReturns c` with `¬Ample c`, infinitely often in `k : ℕ`:
`‖critical k c‖ < ε`, `‖dyn c (k + 1)‖ ≤ A`, `Local.Scaled c (k + 1) A K`, `Shielded c k B`,
`Contacts.gain c k < ε`, `Contacts.gain c (k + 1) < ε`, the logarithmic proximity-drop barrier
holds for all `6 ^ m * ‖critical k c‖ ≤ ε'`, and `Weight.energy c k` obeys the shielded
quartic-ratio lower bound. -/
public theorem unconditional_shielded_scaled_rigidity_of_not_ample :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ K B ε' A' : ℝ, 1 ≤ K ∧ 1 ≤ B ∧ 0 < ε' ∧ 1 ≤ A' ∧
        ∀ c : ℂ, InfiniteReturns c → ¬Ample c →
          ∃ᶠ k : ℕ in atTop,
            ‖critical k c‖ < ε ∧
            ‖dyn c (k + 1)‖ ≤ A ∧
            Local.Scaled c (k + 1) A K ∧
            Shielded c k B ∧
            Contacts.gain c k < ε ∧
            Contacts.gain c (k + 1) < ε ∧
            (∀ m : ℕ, 6 ^ m * ‖critical k c‖ ≤ ε' →
              proximity c k < (1 + δ) * proximity c (k + 1 + m)) ∧
            (∑ i ∈ Finset.range k, (‖critical k c‖ / ‖critical i c‖) ^ 4) / (4 * A') ≤
              Weight.energy c k := by
  obtain ⟨A, hA, hss⟩ := Rescaling.Span.shielded_samples
  refine ⟨A, hA, fun δ ε hδ hε ↦ ?_⟩
  have hA1 : 1 ≤ A := by linarith
  have hApos : 0 < A := by linarith
  obtain ⟨K, hK, hquiet⟩ := Local.quiet_scaled hA1 hε
  obtain ⟨B, hB, hsamples⟩ := hss K (by linarith)
  obtain ⟨ε₁, hε₁, hlenδ⟩ := Rescaling.Span.length hδ hB
  obtain ⟨ε₂, hε₂, hlenε⟩ := Rescaling.Span.length hε hB
  obtain ⟨A', hA', hWE⟩ := weightEnergy_ge_of_shielded hB
  refine ⟨K, B, min ε₁ ε₂, A', hK, hB, lt_min hε₁ hε₂, hA', fun c hinf hnot ↦ ?_⟩
  have hfreq := hsamples c hinf (min ε (min ε₁ ε₂)) (lt_min hε (lt_min hε₁ hε₂))
  have hev := hquiet hinf.exceptional_mem hnot hApos
  refine (hfreq.and_eventually hev).mono ?_
  rintro k ⟨⟨hck, hdyn, hSc, hsh⟩, hqk⟩
  have hck_ε : ‖critical k c‖ < ε := hck.trans_le (min_le_left _ _)
  have hck_ε₂ : ‖critical k c‖ ≤ ε₂ :=
    (hck.le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hgain_succ : Contacts.gain c (k + 1) < ε := by
    have hprox := hlenε hinf.exceptional_mem hsh (m := 0) (by simpa using hck_ε₂)
    have hp : 0 < proximity c (k + 1) := Contacts.proximity_pos hinf.exceptional_mem.2 (k + 1)
    unfold Contacts.gain
    simp only [Nat.add_sub_cancel]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    linarith
  refine ⟨hck_ε, hdyn, hSc, hsh, hqk hdyn hSc, hgain_succ, ?_, hWE hinf.exceptional_mem.2 hsh⟩
  intro m hm
  exact hlenδ hinf.exceptional_mem hsh (hm.trans (min_le_left _ _))

/-! ### 3. Two-sided uniform pinning in `RigidReturn.Sweep.shielded` annuli -/

/-- Two-sided uniform pinning of `Weight.term` and `‖critical n c‖ ^ 2 * FoldScale.rate` in the
swept annulus of `RigidReturn.Sweep.shielded`: for every `B ≥ 1` and `T ≥ 2`, there exist
universal `d > 0`, `ε > 0`, `A ≥ 1` such that at every shielded return `Shielded c n B` of any
`InfiniteReturns c`, there is `z ∈ [T + d, 2 * T]` where EVERY earlier visit `j < n` in the
annulus `((z - d) * ‖critical n c‖, z * ‖critical n c‖]` satisfies uniform parameter-free upper
and lower bounds on both `Weight.term c n j` and `‖critical n c‖ ^ 2 * FoldScale.rate c j`. -/
public theorem sweep_shielded_annulus_weightTerm_and_foldRate {B T : ℝ}
    (hB : 1 ≤ B) (hT : 2 ≤ T) :
    ∃ d ε A : ℝ, 0 < d ∧ 0 < ε ∧ 1 ≤ A ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
        ∃ z ∈ Set.Icc (T + d) (2 * T), ∀ j < n,
          (z - d) * ‖critical n c‖ < dist (critical j c) (critical n c) →
          dist (critical j c) (critical n c) ≤ z * ‖critical n c‖ →
            (T - 1) * ‖critical n c‖ < ‖critical j c‖ ∧
            ‖critical j c‖ ≤ (2 * T + 1) * ‖critical n c‖ ∧
            1 / (4 * A * (2 * T + 1) ^ 4) ≤ Weight.term c n j ∧
            Weight.term c n j ≤ (‖critical n c‖ / ‖critical j c‖) ^ 3 / (2 * ε) ∧
            Weight.term c n j ≤ 1 / (2 * ε * (T - 1) ^ 3) ∧
            ε / (2 * (2 * T + 1)) ≤ ‖critical n c‖ ^ 2 * FoldScale.rate c j ∧
            ‖critical n c‖ ^ 2 * FoldScale.rate c j ≤ A := by
  obtain ⟨d, ε, hd, hε, hsw⟩ := RigidReturn.Sweep.shielded hB (by linarith : (1 : ℝ) ≤ T)
  obtain ⟨A, hA, hunif⟩ := FoldScale.uniform hB
  refine ⟨d, ε, A, hd, hε, hA, fun {c n} hinf hsh ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  obtain ⟨z, hz, hann⟩ := hsw hinf hsh
  refine ⟨z, hz, fun j hj hlo hhi ↦ ?_⟩
  have hcj_pos : 0 < ‖critical j c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna j)
  have hdj_pos : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna j)
  have hdyn_lo : ε ≤ ‖critical n c‖ * ‖dyn c j‖ := hann j hj.le hlo hhi
  have hdist_le : dist (critical j c) (critical n c) ≤ ‖critical j c‖ + ‖critical n c‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le _ _
  have hT1_pos : 0 < T - 1 := by linarith
  have h2T1_pos : 0 < 2 * T + 1 := by linarith
  have hApos : 0 < A := by linarith
  have hcj_lo : (T - 1) * ‖critical n c‖ < ‖critical j c‖ := by
    have hzd : T ≤ z - d := by linarith [hz.1]
    have h1 : T * ‖critical n c‖ ≤ (z - d) * ‖critical n c‖ :=
      mul_le_mul_of_nonneg_right hzd hcn.le
    linarith
  have hcj_hi : ‖critical j c‖ ≤ (2 * T + 1) * ‖critical n c‖ := by
    have htri : ‖critical j c‖ ≤ dist (critical j c) (critical n c) + ‖critical n c‖ := by
      rw [dist_eq_norm]
      calc ‖critical j c‖ = ‖(critical j c - critical n c) + critical n c‖ := by ring_nf
        _ ≤ ‖critical j c - critical n c‖ + ‖critical n c‖ := norm_add_le _ _
    have hz2 : z * ‖critical n c‖ ≤ (2 * T) * ‖critical n c‖ :=
      mul_le_mul_of_nonneg_right hz.2 hcn.le
    linarith
  have hratio_ge : 1 / (2 * T + 1) ≤ ‖critical n c‖ / ‖critical j c‖ := by
    rw [div_le_div_iff₀ h2T1_pos hcj_pos]
    linarith
  have hratio_le : ‖critical n c‖ / ‖critical j c‖ ≤ 1 / (T - 1) := by
    rw [div_le_div_iff₀ hcj_pos hT1_pos]
    linarith
  have hrate_hi : ‖critical n c‖ ^ 2 * FoldScale.rate c j ≤ A := (hunif hna hsh).1 j hj
  have hwt_lo : 1 / (4 * A * (2 * T + 1) ^ 4) ≤ Weight.term c n j := by
    have hpow : (1 / (2 * T + 1)) ^ 4 ≤ (‖critical n c‖ / ‖critical j c‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hratio_ge 4
    have hr_pos := foldRate_mul_sq_pos_of_not_attracting hna n j
    rw [weightTerm_eq_div_foldRate hna n j]
    have h1 : (1 / (2 * T + 1)) ^ 4 / (4 * A) ≤
        (‖critical n c‖ / ‖critical j c‖) ^ 4 / (4 * (‖critical n c‖ ^ 2 * FoldScale.rate c j)) := by
      calc (1 / (2 * T + 1)) ^ 4 / (4 * A)
          ≤ (‖critical n c‖ / ‖critical j c‖) ^ 4 / (4 * A) :=
            div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ (‖critical n c‖ / ‖critical j c‖) ^ 4 /
              (4 * (‖critical n c‖ ^ 2 * FoldScale.rate c j)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have heq : (1 / (2 * T + 1)) ^ 4 / (4 * A) = 1 / (4 * A * (2 * T + 1) ^ 4) := by
      field_simp [hApos.ne', h2T1_pos.ne']
    rwa [heq] at h1
  have hwt_hi1 : Weight.term c n j ≤ (‖critical n c‖ / ‖critical j c‖) ^ 3 / (2 * ε) := by
    unfold Weight.term
    rw [Rescaling.critical_step, div_pow]
    have heq : ‖critical n c‖ ^ 2 / ‖critical j c‖ ^ 2 / (2 * ‖critical j c‖ * ‖dyn c j‖) =
        (‖critical n c‖ / ‖critical j c‖) ^ 3 / (2 * (‖critical n c‖ * ‖dyn c j‖)) := by
      field_simp [hcn.ne', hcj_pos.ne', hdj_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hwt_hi2 : Weight.term c n j ≤ 1 / (2 * ε * (T - 1) ^ 3) := by
    have hpow : (‖critical n c‖ / ‖critical j c‖) ^ 3 ≤ (1 / (T - 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hratio_le 3
    have h1 : (‖critical n c‖ / ‖critical j c‖) ^ 3 / (2 * ε) ≤ (1 / (T - 1)) ^ 3 / (2 * ε) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    have heq : (1 / (T - 1)) ^ 3 / (2 * ε) = 1 / (2 * ε * (T - 1) ^ 3) := by
      field_simp [hε.ne', hT1_pos.ne']
    exact hwt_hi1.trans (h1.trans_eq heq)
  have hrate_lo : ε / (2 * (2 * T + 1)) ≤ ‖critical n c‖ ^ 2 * FoldScale.rate c j := by
    unfold FoldScale.rate
    have heq : ‖critical n c‖ ^ 2 * (‖dyn c j‖ / (2 * ‖critical j c‖)) =
        (‖critical n c‖ * ‖dyn c j‖) * (‖critical n c‖ / ‖critical j c‖) / 2 := by
      field_simp [hcj_pos.ne']
    rw [heq]
    have hmul : ε * (1 / (2 * T + 1)) ≤
        (‖critical n c‖ * ‖dyn c j‖) * (‖critical n c‖ / ‖critical j c‖) :=
      mul_le_mul hdyn_lo hratio_ge (by positivity) (by positivity)
    have h2 : ε * (1 / (2 * T + 1)) / 2 = ε / (2 * (2 * T + 1)) := by
      field_simp [h2T1_pos.ne']
    linarith
  exact ⟨hcj_lo, hcj_hi, hwt_lo, hwt_hi1, hwt_hi2, hrate_lo, hrate_hi⟩

/-- Cardinality bounds on any finset `S` of earlier visits inside a swept annulus of
`sweep_shielded_annulus_weightTerm_and_foldRate`, controlled simultaneously by
`Weight.energy c n` and by the swept-annulus fold-rate sum. -/
public theorem sweep_shielded_annulus_card_bounds {B T : ℝ}
    (hB : 1 ≤ B) (hT : 2 ≤ T) :
    ∃ d ε A : ℝ, 0 < d ∧ 0 < ε ∧ 1 ≤ A ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
        ∃ z ∈ Set.Icc (T + d) (2 * T), ∀ S : Finset ℕ,
          (∀ j ∈ S, j < n ∧
            (z - d) * ‖critical n c‖ < dist (critical j c) (critical n c) ∧
            dist (critical j c) (critical n c) ≤ z * ‖critical n c‖) →
          (S.card : ℝ) ≤ 4 * A * (2 * T + 1) ^ 4 * Weight.energy c n ∧
          (S.card : ℝ) ≤ (2 * (2 * T + 1) / ε) *
            ∑ j ∈ S, ‖critical n c‖ ^ 2 * FoldScale.rate c j := by
  obtain ⟨d, ε, A, hd, hε, hA, hpin⟩ := sweep_shielded_annulus_weightTerm_and_foldRate hB hT
  refine ⟨d, ε, A, hd, hε, hA, fun {c n} hinf hsh ↦ ?_⟩
  obtain ⟨z, hz, hann⟩ := hpin hinf hsh
  refine ⟨z, hz, fun S hS ↦ ?_⟩
  have hSsub : S ⊆ Finset.range n := fun j hj ↦ Finset.mem_range.mpr (hS j hj).1
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hwt_sum : (S.card : ℝ) * (1 / (4 * A * (2 * T + 1) ^ 4)) ≤ Weight.energy c n := by
    calc (S.card : ℝ) * (1 / (4 * A * (2 * T + 1) ^ 4))
        = ∑ _j ∈ S, (1 / (4 * A * (2 * T + 1) ^ 4)) := by simp
      _ ≤ ∑ j ∈ S, Weight.term c n j :=
          Finset.sum_le_sum fun j hj ↦ (hann j (hS j hj).1 (hS j hj).2.1 (hS j hj).2.2).2.2.1
      _ ≤ ∑ j ∈ Finset.range n, Weight.term c n j :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun j _ _ ↦
            (weightTerm_pos_of_not_attracting hna n j).le
      _ = Weight.energy c n := rfl
  have hrate_sum : (S.card : ℝ) * (ε / (2 * (2 * T + 1))) ≤
      ∑ j ∈ S, ‖critical n c‖ ^ 2 * FoldScale.rate c j := by
    calc (S.card : ℝ) * (ε / (2 * (2 * T + 1)))
        = ∑ _j ∈ S, (ε / (2 * (2 * T + 1))) := by simp
      _ ≤ ∑ j ∈ S, ‖critical n c‖ ^ 2 * FoldScale.rate c j :=
          Finset.sum_le_sum fun j hj ↦ (hann j (hS j hj).1 (hS j hj).2.1 (hS j hj).2.2).2.2.2.2.2.1
  have hpos1 : 0 < 4 * A * (2 * T + 1) ^ 4 := by positivity
  have hpos2 : 0 < 2 * (2 * T + 1) := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left hwt_sum hpos1.le
    have heq : 4 * A * (2 * T + 1) ^ 4 * ((S.card : ℝ) * (1 / (4 * A * (2 * T + 1) ^ 4))) =
        (S.card : ℝ) := by field_simp [hpos1.ne']
    linarith
  · have hpos3 : 0 < 2 * (2 * T + 1) / ε := div_pos hpos2 hε
    have := mul_le_mul_of_nonneg_left hrate_sum hpos3.le
    have heq : 2 * (2 * T + 1) / ε * ((S.card : ℝ) * (ε / (2 * (2 * T + 1)))) =
        (S.card : ℝ) := by field_simp [hε.ne', hpos2.ne']
    linarith

/-! ### 4. `ProjectionRate.collapse` precritical collapse at `Guided` scales -/

/-- At any `Guided c N k L τ` scale (`0 < τ < 1`, `c ∉ attracting`) with a return-free window
`∀ i < k, k - i ≤ m → T * ‖critical k c‖ < ‖critical i c‖` (`m ≤ k`), all precritical points
of depth `< m` in `closedBall c (C * ‖critical k c‖ ^ 2)` collapse to diameter
`< ε * ‖critical k c‖ ^ 2`. -/
public theorem debit_collapse_of_guided_gap {τ C ε : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {N k m : ℕ} {L : ℝ},
      c ∉ attracting → Guided c N k L τ → m ≤ k →
      (∀ i < k, k - i ≤ m → T * ‖critical k c‖ < ‖critical i c‖) →
      ∀ {i j : ℕ} {x y : ℂ}, i < m → j < m →
        (quad c)^[i] x = 0 → (quad c)^[j] y = 0 →
        dist x c ≤ C * ‖critical k c‖ ^ 2 → dist y c ≤ C * ‖critical k c‖ ^ 2 →
        dist x y < ε * ‖critical k c‖ ^ 2 := by
  have hB : 1 ≤ 4 * stretch (1 - τ) ^ 2 := by
    have h1 : 1 ≤ stretch (1 - τ) := Ramified.Landing.FullPull.Gap.stretch_one hτ0 hτ1
    have hsq : 1 ≤ stretch (1 - τ) ^ 2 := one_le_pow₀ h1
    linarith
  obtain ⟨T, hT, hcol⟩ := ProjectionRate.collapse hB hC hε
  exact ⟨T, hT, fun {c N k m L} hna hG hm hgap {i j x y} hi hj hx hy hxc hyc ↦
    hcol hna hG.shielded hm hgap hi hj hx hy hxc hyc⟩

end
end MandelbrotArea.Periods
