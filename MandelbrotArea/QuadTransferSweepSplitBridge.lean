module

public import MandelbrotArea.QuadTransferInnerBallBridge
public import MandelbrotArea.RimReturnGapSweepFinite
public import MandelbrotArea.RimReturnGapTimeSupply
public import MandelbrotArea.RimReturnGapTubeQuiet

/-!
# QuadTransfer–SweepSplit, Finite Ball Decomposition, and TimeGap Bridge

This module attacks both branches of `unconditional_shielded_samples_inner_ball_or_small_dyn`
from `QuadTransferInnerBallBridge` by bridging `RimReturnGapSweepSplit` / `RimReturnGapSweepWindow`
/ `RimReturnGapSweepFinite` / `RimReturnGapSweepHole`, `RimReturnGapTimeSupply`, and
`RimReturnGapTubeQuiet` directly into `Weight.term` and `Weight.energy`:

1. **Exact `Split` ↔ `Weight.term` / `Weight.energy` pinning (`split_pinning_of_shielded`)**:
   At any `Shielded c n B` scale with `Split c n m i T δ` (`i + 1 = n - m`, `m < n`,
   `‖critical m c‖ ≤ T * ‖critical n c‖`, `δ ≤ ‖dyn c (m + 1)‖`,
   `‖critical i c‖ ≤ T * ‖critical n c‖`, `δ * ‖dyn c (n + 1)‖ ≤ ‖dyn c (i + 1)‖`,
   `δ * ‖dyn c (i + 1)‖ ≤ ‖dyn c (n + 1)‖`):
   - the strong early companion `m < n` is two-sidedly pinned at scale `‖critical n c‖` with
     `Real.sqrt (δ / (4 * A')) * ‖critical n c‖ ≤ ‖critical m c‖ ≤ T * ‖critical n c‖` and
     `1 / (4 * A' * T ^ 4) ≤ Weight.term c n m ≤ 4 * A' / δ ^ 2`;
   - the late companion `i < n` satisfies
     `Real.sqrt (δ * ‖dyn c (n + 1)‖ / (4 * A')) * ‖critical n c‖ ≤ ‖critical i c‖ ≤ T * ‖critical n c‖`,
     `δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`,
     and `‖dyn c (n + 1)‖ ^ 2 * Weight.term c n i ≤ 4 * A' / δ ^ 2`.

2. **Branch (b) unconditional small-`dyn` `Weight.energy` floor & bounded-energy derivative floor**:
   Combining `Sweep.weak_split` with `split_pinning_of_shielded`, every small-derivative
   `Shielded` scale (`‖dyn c (n + 1)‖ ≤ θ(B, q)`) unconditionally admits a `q`-deep `Split`
   with `δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`
   and `δ / (T ^ 2 * θ) ≤ Weight.energy c n`. Contrapositively, `Weight.energy c n ≤ M` on
   `Shielded c n B` unconditionally forces a uniform derivative floor `θ(B, M) < ‖dyn c (n + 1)‖`.

3. **Branch (a) universal `C`-ball cardinality cap, `Weight.energy` cap, and outer-tail split**:
   At any `Shielded c k B` + `Local.Scaled c (k + 1) A K` scale with `δ₀ ≤ ‖dyn c (k + 1)‖` and
   `C ^ 2 + 1 ≤ K * δ₀`, every `i < k` in the `C`-ball `S = {i < k | ‖critical i c‖ ≤ C * ‖critical k c‖}`
   has `δ₀ / A ≤ ‖dyn c (i + 1)‖`, so `Sweep.count` bounds `S.card ≤ M(B, C, δ₀ / A)` and
   `inner_ball_and_weightTerm_cap_of_shielded_local_scaled` caps the entire `C`-ball energy
   `∑ i ∈ S, Weight.term c k i ≤ M * (4 * A ^ 2 * A' / δ₀ ^ 2)`, isolating all excess
   `Weight.energy c k` into the outer tail `{i < k | C * ‖critical k c‖ < ‖critical i c‖}`.

4. **Unconditional `Sweep.finite` strong/weak ball-energy decomposition**:
   At every `Shielded c k B` scale (without `Local.Scaled` or `¬Ample`), the `C`-ball splits
   into at most `N` strong returns (each bounded away from `0` and with total `Weight.energy`
   contribution `≤ N * (4 * A' / θ ^ 2)`) and weak returns, every one of which is `q`-deeply
   split by one of at most `M` strong early returns and satisfies
   `δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`.

5. **Zero-area criteria and obstructions on `¬Ample c`**:
   - `Sweep.fixed_gain` + `split_pinning_of_shielded` forces
     `δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n` eventually at `Shielded` fixed-gain
     proximity-drop scales on `¬Ample c`, yielding a new zero-area criterion when
     `‖dyn c (n + 1)‖ * Weight.energy c n` drops arbitrarily small at such scales.
   - `TimeGap.all_last` + `weightTerm_ge_of_shielded` forces a late `Weight.term` floor
     `1 / (4 * A' * T ^ 4) ≤ Weight.term c n i` (`m * (n - i) < n + 1`) whenever no
     `Landing.Supply c A` exists.
   - `PhaseTube.coverage` yields planar measure `0` for `InfiniteReturns` parameters with
     frequent `Shielded c n B ∧ δ ≤ Contacts.gain c n`.
-/

@[expose] public section

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open MandelbrotArea.Schottky
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale
open MandelbrotArea.Univalent

/-! ### 1. Exact `Split` ↔ `Weight.term` / `Weight.energy` pinning -/

/-- Under `Shielded c n B`, any earlier return `j < n` with a derivative floor `γ ≤ ‖dyn c (j + 1)‖`
is bounded away from `0` and has a uniform `Weight.term c n j` cap. -/
public lemma inner_ball_and_weightTerm_cap_of_shielded_dyn_floor {B : ℝ} (hB : 1 ≤ B) :
    ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {n j : ℕ} {γ : ℝ},
      c ∉ attracting → Shielded c n B → j < n → 0 < γ → γ ≤ ‖dyn c (j + 1)‖ →
      Real.sqrt (γ / (4 * A')) * ‖critical n c‖ ≤ ‖critical j c‖ ∧
      Weight.term c n j ≤ 4 * A' / γ ^ 2 := by
  obtain ⟨A', hA', hge⟩ := weightTerm_ge_of_shielded hB
  refine ⟨A', hA', fun {c n j γ} hna hsh hj hγ hdyn ↦ ?_⟩
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  have hcj : 0 < ‖critical j c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna j)
  have hdj : 0 < ‖dyn c (j + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (j + 1))
  have hlo : (‖critical n c‖ / ‖critical j c‖) ^ 4 / (4 * A') ≤ Weight.term c n j :=
    hge hna hsh j hj
  have hhi : Weight.term c n j ≤ (‖critical n c‖ / ‖critical j c‖) ^ 2 / γ := by
    unfold Weight.term
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hγ hdyn
  have hcmp : (‖critical n c‖ / ‖critical j c‖) ^ 4 / (4 * A') ≤
      (‖critical n c‖ / ‖critical j c‖) ^ 2 / γ := hlo.trans hhi
  have h4A' : 0 < 4 * A' := by positivity
  have hqpos : 0 < (‖critical n c‖ / ‖critical j c‖) ^ 2 := by positivity
  have hratio_sq : (‖critical n c‖ / ‖critical j c‖) ^ 2 ≤ 4 * A' / γ := by
    have hmul : (‖critical n c‖ / ‖critical j c‖) ^ 4 ≤
        (4 * A' / γ) * (‖critical n c‖ / ‖critical j c‖) ^ 2 := by
      have h1 := (div_le_iff₀ h4A').mp hcmp
      calc (‖critical n c‖ / ‖critical j c‖) ^ 4
          ≤ (‖critical n c‖ / ‖critical j c‖) ^ 2 / γ * (4 * A') := h1
        _ = (4 * A' / γ) * (‖critical n c‖ / ‖critical j c‖) ^ 2 := by ring
    have hpow : (‖critical n c‖ / ‖critical j c‖) ^ 4 =
        (‖critical n c‖ / ‖critical j c‖) ^ 2 * (‖critical n c‖ / ‖critical j c‖) ^ 2 := by ring
    rw [hpow] at hmul
    exact le_of_mul_le_mul_right hmul hqpos
  have hsq : γ * ‖critical n c‖ ^ 2 ≤ 4 * A' * ‖critical j c‖ ^ 2 := by
    have h1 : ‖critical n c‖ ^ 2 / ‖critical j c‖ ^ 2 ≤ 4 * A' / γ := by
      rwa [div_pow] at hratio_sq
    have h2 := (div_le_div_iff₀ (by positivity : 0 < ‖critical j c‖ ^ 2) hγ).mp h1
    linarith
  have hsqrt : Real.sqrt (γ / (4 * A')) * ‖critical n c‖ ≤ ‖critical j c‖ := by
    have hsq_le : (Real.sqrt (γ / (4 * A')) * ‖critical n c‖) ^ 2 ≤ ‖critical j c‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ h4A']
      linarith
    exact le_of_sq_le_sq hsq_le hcj.le
  have hcap : Weight.term c n j ≤ 4 * A' / γ ^ 2 := by
    calc Weight.term c n j
        ≤ (‖critical n c‖ / ‖critical j c‖) ^ 2 / γ := hhi
      _ ≤ (4 * A' / γ) / γ := div_le_div_of_nonneg_right hratio_sq hγ.le
      _ = 4 * A' / γ ^ 2 := by ring
  exact ⟨hsqrt, hcap⟩

/-- Exact algebraic pinning of `RigidReturn.Sweep.Split c n m i T δ` against `Weight.term` and
`Weight.energy` at a `Shielded c n B` scale. -/
public theorem split_pinning_of_shielded {B : ℝ} (hB : 1 ≤ B) :
    ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {n m i : ℕ} {T δ : ℝ},
      c ∉ attracting → Shielded c n B → 0 < T → 0 < δ →
      RigidReturn.Sweep.Split c n m i T δ →
      i < n ∧
      Real.sqrt (δ / (4 * A')) * ‖critical n c‖ ≤ ‖critical m c‖ ∧
      ‖critical m c‖ ≤ T * ‖critical n c‖ ∧
      1 / (4 * A' * T ^ 4) ≤ Weight.term c n m ∧
      Weight.term c n m ≤ 4 * A' / δ ^ 2 ∧
      Real.sqrt (δ * ‖dyn c (n + 1)‖ / (4 * A')) * ‖critical n c‖ ≤ ‖critical i c‖ ∧
      ‖critical i c‖ ≤ T * ‖critical n c‖ ∧
      δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ∧
      ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n ∧
      ‖dyn c (n + 1)‖ ^ 2 * Weight.term c n i ≤ 4 * A' / δ ^ 2 := by
  obtain ⟨A', hA', hge⟩ := weightTerm_ge_of_shielded hB
  refine ⟨A', hA', fun {c n m i T δ} hna hsh hT hδ hsp ↦ ?_⟩
  have hm : m < n := hsp.prior
  have hi : i < n := by have := hsp.time; omega
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  have hcm : 0 < ‖critical m c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna m)
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hdn : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (n + 1))
  have hdi : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (i + 1))
  have h4A' : 0 < 4 * A' := by positivity
  -- Pinning for strong early companion m
  have hm_lo : (‖critical n c‖ / ‖critical m c‖) ^ 4 / (4 * A') ≤ Weight.term c n m :=
    hge hna hsh m hm
  have hm_hi : Weight.term c n m ≤ (‖critical n c‖ / ‖critical m c‖) ^ 2 / δ := by
    unfold Weight.term
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hδ hsp.strong
  have hm_ratio : (‖critical n c‖ / ‖critical m c‖) ^ 2 ≤ 4 * A' / δ := by
    have hmul : (‖critical n c‖ / ‖critical m c‖) ^ 4 ≤
        (4 * A' / δ) * (‖critical n c‖ / ‖critical m c‖) ^ 2 := by
      have h1 := (div_le_iff₀ h4A').mp (hm_lo.trans hm_hi)
      calc (‖critical n c‖ / ‖critical m c‖) ^ 4
          ≤ (‖critical n c‖ / ‖critical m c‖) ^ 2 / δ * (4 * A') := h1
        _ = (4 * A' / δ) * (‖critical n c‖ / ‖critical m c‖) ^ 2 := by ring
    have hpow : (‖critical n c‖ / ‖critical m c‖) ^ 4 =
        (‖critical n c‖ / ‖critical m c‖) ^ 2 * (‖critical n c‖ / ‖critical m c‖) ^ 2 := by ring
    rw [hpow] at hmul
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hm_sqrt : Real.sqrt (δ / (4 * A')) * ‖critical n c‖ ≤ ‖critical m c‖ := by
    have h1 : ‖critical n c‖ ^ 2 / ‖critical m c‖ ^ 2 ≤ 4 * A' / δ := by
      rwa [div_pow] at hm_ratio
    have h2 := (div_le_div_iff₀ (by positivity : 0 < ‖critical m c‖ ^ 2) hδ).mp h1
    have hsq_le : (Real.sqrt (δ / (4 * A')) * ‖critical n c‖) ^ 2 ≤ ‖critical m c‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ h4A']
      linarith
    exact le_of_sq_le_sq hsq_le hcm.le
  have hm_term_lo : 1 / (4 * A' * T ^ 4) ≤ Weight.term c n m := by
    have hinv : 1 / T ≤ ‖critical n c‖ / ‖critical m c‖ := by
      rw [div_le_div_iff₀ hT hcm]
      linarith [hsp.early]
    have hpow : (1 / T) ^ 4 ≤ (‖critical n c‖ / ‖critical m c‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    calc 1 / (4 * A' * T ^ 4)
        = (1 / T) ^ 4 / (4 * A') := by ring
      _ ≤ (‖critical n c‖ / ‖critical m c‖) ^ 4 / (4 * A') :=
          div_le_div_of_nonneg_right hpow h4A'.le
      _ ≤ Weight.term c n m := hm_lo
  have hm_term_hi : Weight.term c n m ≤ 4 * A' / δ ^ 2 := by
    calc Weight.term c n m
        ≤ (‖critical n c‖ / ‖critical m c‖) ^ 2 / δ := hm_hi
      _ ≤ (4 * A' / δ) / δ := div_le_div_of_nonneg_right hm_ratio hδ.le
      _ = 4 * A' / δ ^ 2 := by ring
  -- Pinning for late companion i
  have hγ : 0 < δ * ‖dyn c (n + 1)‖ := by positivity
  have hi_lo : (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * A') ≤ Weight.term c n i :=
    hge hna hsh i hi
  have hi_hi : Weight.term c n i ≤ (‖critical n c‖ / ‖critical i c‖) ^ 2 / (δ * ‖dyn c (n + 1)‖) := by
    unfold Weight.term
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hγ hsp.lower
  have hi_ratio : (‖critical n c‖ / ‖critical i c‖) ^ 2 ≤ 4 * A' / (δ * ‖dyn c (n + 1)‖) := by
    have hmul : (‖critical n c‖ / ‖critical i c‖) ^ 4 ≤
        (4 * A' / (δ * ‖dyn c (n + 1)‖)) * (‖critical n c‖ / ‖critical i c‖) ^ 2 := by
      have h1 := (div_le_iff₀ h4A').mp (hi_lo.trans hi_hi)
      calc (‖critical n c‖ / ‖critical i c‖) ^ 4
          ≤ (‖critical n c‖ / ‖critical i c‖) ^ 2 / (δ * ‖dyn c (n + 1)‖) * (4 * A') := h1
        _ = (4 * A' / (δ * ‖dyn c (n + 1)‖)) * (‖critical n c‖ / ‖critical i c‖) ^ 2 := by ring
    have hpow : (‖critical n c‖ / ‖critical i c‖) ^ 4 =
        (‖critical n c‖ / ‖critical i c‖) ^ 2 * (‖critical n c‖ / ‖critical i c‖) ^ 2 := by ring
    rw [hpow] at hmul
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hi_sqrt : Real.sqrt (δ * ‖dyn c (n + 1)‖ / (4 * A')) * ‖critical n c‖ ≤ ‖critical i c‖ := by
    have h1 : ‖critical n c‖ ^ 2 / ‖critical i c‖ ^ 2 ≤ 4 * A' / (δ * ‖dyn c (n + 1)‖) := by
      rwa [div_pow] at hi_ratio
    have h2 := (div_le_div_iff₀ (by positivity : 0 < ‖critical i c‖ ^ 2) hγ).mp h1
    have hsq_le : (Real.sqrt (δ * ‖dyn c (n + 1)‖ / (4 * A')) * ‖critical n c‖) ^ 2 ≤
        ‖critical i c‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ h4A']
      linarith
    exact le_of_sq_le_sq hsq_le hci.le
  have hi_dyn_term_lo : δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i := by
    have hci_sq : ‖critical i c‖ ^ 2 ≤ T ^ 2 * ‖critical n c‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hsp.late 2
      rwa [mul_pow] at h
    have hratio_ge : 1 / T ^ 2 ≤ ‖critical n c‖ ^ 2 / ‖critical i c‖ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hd_ge : δ ≤ ‖dyn c (n + 1)‖ / ‖dyn c (i + 1)‖ := (le_div_iff₀ hdi).mpr hsp.upper
    unfold Weight.term
    rw [div_pow]
    have heq : ‖dyn c (n + 1)‖ * (‖critical n c‖ ^ 2 / ‖critical i c‖ ^ 2 / ‖dyn c (i + 1)‖) =
        (‖dyn c (n + 1)‖ / ‖dyn c (i + 1)‖) * (‖critical n c‖ ^ 2 / ‖critical i c‖ ^ 2) := by ring
    rw [heq]
    calc δ / T ^ 2
        = δ * (1 / T ^ 2) := by ring
      _ ≤ (‖dyn c (n + 1)‖ / ‖dyn c (i + 1)‖) * (‖critical n c‖ ^ 2 / ‖critical i c‖ ^ 2) :=
          mul_le_mul hd_ge hratio_ge (by positivity) (by positivity)
  have hi_le_energy : Weight.term c n i ≤ Weight.energy c n := by
    unfold Weight.energy
    exact Finset.single_le_sum (fun j _ ↦ by unfold Weight.term; positivity)
      (Finset.mem_range.mpr hi)
  have hi_dyn_le_energy : ‖dyn c (n + 1)‖ * Weight.term c n i ≤
      ‖dyn c (n + 1)‖ * Weight.energy c n :=
    mul_le_mul_of_nonneg_left hi_le_energy hdn.le
  have hi_sq_cap : ‖dyn c (n + 1)‖ ^ 2 * Weight.term c n i ≤ 4 * A' / δ ^ 2 := by
    have h1 : Weight.term c n i ≤ (4 * A' / (δ * ‖dyn c (n + 1)‖)) / (δ * ‖dyn c (n + 1)‖) :=
      hi_hi.trans (div_le_div_of_nonneg_right hi_ratio hγ.le)
    have h2 : (4 * A' / (δ * ‖dyn c (n + 1)‖)) / (δ * ‖dyn c (n + 1)‖) =
        (4 * A' / δ ^ 2) / ‖dyn c (n + 1)‖ ^ 2 := by field_simp
    rw [h2, le_div_iff₀ (by positivity : 0 < ‖dyn c (n + 1)‖ ^ 2)] at h1
    linarith
  exact ⟨hi, hm_sqrt, hsp.early, hm_term_lo, hm_term_hi, hi_sqrt, hsp.late,
    hi_dyn_term_lo, hi_dyn_le_energy, hi_sq_cap⟩

/-! ### 2. Branch (b): Unconditional small-`dyn` `Weight.energy` floor & derivative floor -/

/-- Unconditional small-`dyn` `Weight.energy` explosion on `Shielded` scales: via
`RigidReturn.Sweep.weak_split`, whenever `‖dyn c (n + 1)‖ ≤ θ(B, q)` at a `Shielded c n B` scale,
there exists a `q`-deep `Split c n m i T δ` whose late companion `i < n` forces
`δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n` and
`δ / (T ^ 2 * θ) ≤ Weight.energy c n`. -/
public theorem unconditional_small_dyn_late_weightTerm_floor {B : ℝ} (hB : 1 ≤ B) :
    ∃ T δ A' : ℝ, 1 ≤ T ∧ 0 < δ ∧ 1 ≤ A' ∧ ∀ q : ℕ, ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B → ‖dyn c (n + 1)‖ ≤ θ →
        ∃ m i : ℕ, m < n ∧ i < n ∧ i + 1 = n - m ∧ q * (m + 1) ≤ n + 1 ∧
          RigidReturn.Sweep.Split c n m i T δ ∧
          Real.sqrt (δ / (4 * A')) * ‖critical n c‖ ≤ ‖critical m c‖ ∧
          δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ∧
          ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n ∧
          δ / (T ^ 2 * θ) ≤ Weight.energy c n := by
  obtain ⟨T, δ, hT, hδ, hws⟩ := RigidReturn.Sweep.weak_split hB
  obtain ⟨A', hA', hpin⟩ := split_pinning_of_shielded hB
  have hTpos : 0 < T := by linarith
  refine ⟨T, δ, A', hT, hδ, hA', fun q ↦ ?_⟩
  obtain ⟨θ, hθ, hq⟩ := hws q
  refine ⟨θ, hθ, fun {c n} hinf hsh hdyn ↦ ?_⟩
  obtain ⟨m, hmq, i, hsp⟩ := hq hinf hsh hdyn
  obtain ⟨hi, hm_sqrt, _, _, _, _, _, hlo, hle, _⟩ :=
    hpin hinf.exceptional_mem.2 hsh hTpos hδ hsp
  have hdn : 0 < ‖dyn c (n + 1)‖ :=
    norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hinf.exceptional_mem.2 (n + 1))
  have henergy : δ / (T ^ 2 * θ) ≤ Weight.energy c n := by
    have h1 : δ / T ^ 2 ≤ θ * Weight.energy c n := by
      have he0 : 0 ≤ Weight.energy c n := by
        unfold Weight.energy
        exact Finset.sum_nonneg fun j _ ↦ by unfold Weight.term; positivity
      calc δ / T ^ 2
          ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := hlo.trans hle
        _ ≤ θ * Weight.energy c n := mul_le_mul_of_nonneg_right hdyn he0
    rw [div_le_iff₀ (by positivity : 0 < T ^ 2 * θ)]
    have h2 := (div_le_iff₀ (by positivity : 0 < T ^ 2)).mp h1
    linarith
  exact ⟨m, i, hsp.prior, hi, hsp.time, hmq, hsp, hm_sqrt, hlo, hle, henergy⟩

/-- Bounded `Weight.energy` at a `Shielded` scale unconditionally forces a uniform derivative
lower bound `θ < ‖dyn c (n + 1)‖` (reducing bounded-energy `Shielded` scales to Branch (a)). -/
public theorem dyn_floor_of_shielded_bounded_weightEnergy {B M : ℝ} (hB : 1 ≤ B) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → Shielded c n B → Weight.energy c n ≤ M →
      θ < ‖dyn c (n + 1)‖ := by
  obtain ⟨T, δ, _, hT, hδ, _, hfl⟩ := unconditional_small_dyn_late_weightTerm_floor hB
  obtain ⟨θ₀, hθ₀, hq⟩ := hfl 0
  let θ := min θ₀ (δ / (T ^ 2 * (M + 1)))
  have hθ : 0 < θ := lt_min hθ₀ (by positivity)
  refine ⟨θ, hθ, fun {c n} hinf hsh hE ↦ ?_⟩
  by_contra! hle
  have hle0 : ‖dyn c (n + 1)‖ ≤ θ₀ := hle.trans (min_le_left _ _)
  have hle1 : ‖dyn c (n + 1)‖ ≤ δ / (T ^ 2 * (M + 1)) := hle.trans (min_le_right _ _)
  obtain ⟨_, _, _, _, _, _, _, _, hlo, hleE, _⟩ := hq hinf hsh hle0
  have h1 : δ / T ^ 2 ≤ (δ / (T ^ 2 * (M + 1))) * M := by
    have hE0 : 0 ≤ Weight.energy c n := by
      unfold Weight.energy
      exact Finset.sum_nonneg fun j _ ↦ by unfold Weight.term; positivity
    calc δ / T ^ 2
        ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := hlo.trans hleE
      _ ≤ (δ / (T ^ 2 * (M + 1))) * M := mul_le_mul hle1 hE hE0 (by positivity)
  have h2 : (δ / (T ^ 2 * (M + 1))) * M < δ / T ^ 2 := by
    have hM1 : 0 < M + 1 := by linarith
    have hT2 : 0 < T ^ 2 := by positivity
    rw [show (δ / (T ^ 2 * (M + 1))) * M = (δ / T ^ 2) * (M / (M + 1)) by field_simp]
    have hfrac : M / (M + 1) < 1 := (div_lt_one hM1).mpr (by linarith)
    nlinarith [div_pos hδ hT2]
  linarith

/-! ### 3. Branch (a): Universal `C`-ball cardinality cap, `Weight.energy` cap, and outer-tail split -/

/-- Branch (a) complete ball decomposition: at any `Shielded c k B` + `Local.Scaled c (k + 1) A K`
scale with `δ₀ ≤ ‖dyn c (k + 1)‖` and `C ^ 2 + 1 ≤ K * δ₀`, the `C`-ball
`S = {i < k | ‖critical i c‖ ≤ C * ‖critical k c‖}` has uniformly bounded cardinality `S.card ≤ M`,
uniform derivative floor `δ₀ / A ≤ ‖dyn c (i + 1)‖`, uniform inner-ball exclusion
`Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖`, and uniformly capped
`Weight.energy` contribution `≤ M * (4 * A ^ 2 * A' / δ₀ ^ 2)`, isolating all excess
`Weight.energy c k` into the outer tail `{i < k | C * ‖critical k c‖ < ‖critical i c‖}`. -/
public theorem shielded_local_scaled_ball_card_and_energy_cap {B C A δ₀ : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hδ₀ : 0 < δ₀) :
    ∃ M : ℕ, ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {K : ℝ},
      InfiniteReturns c → Shielded c k B → Local.Scaled c (k + 1) A K →
      δ₀ ≤ ‖dyn c (k + 1)‖ → C ^ 2 + 1 ≤ K * δ₀ →
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      S.card ≤ M ∧
      (∀ i ∈ S,
        δ₀ / A ≤ ‖dyn c (i + 1)‖ ∧
        Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ ∧
        Weight.term c k i ≤ 4 * A ^ 2 * A' / δ₀ ^ 2) ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) ∧
      Weight.energy c k ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) + ∑ i ∈ Sout, Weight.term c k i := by
  obtain ⟨M, hcnt⟩ := RigidReturn.Sweep.count hB hC (div_pos hδ₀ hA)
  obtain ⟨A', hA', hinner⟩ := inner_ball_and_weightTerm_cap_of_shielded_local_scaled hB
  refine ⟨M, A', hA', fun {c k K} hinf hsh hS hdyn hCK ↦ ?_⟩
  dsimp only
  set S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
  set Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hdk : 0 < ‖dyn c (k + 1)‖ := lt_of_lt_of_le hδ₀ hdyn
  have hK0 : 0 ≤ K := by
    have h1 : 0 < C ^ 2 + 1 := by positivity
    nlinarith
  have hmem : ∀ i ∈ S,
      δ₀ / A ≤ ‖dyn c (i + 1)‖ ∧
      Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ ∧
      Weight.term c k i ≤ 4 * A ^ 2 * A' / δ₀ ^ 2 := by
    intro i hiS
    rw [Finset.mem_filter, Finset.mem_range] at hiS
    obtain ⟨hik, hci_le⟩ := hiS
    have hsq : ‖critical i c‖ ^ 2 ≤ C ^ 2 * ‖critical k c‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hci_le 2
      rwa [mul_pow] at h
    have htri : dist (critical (i + 1) c) (critical (k + 1) c) ≤
        ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by
      calc dist (critical (i + 1) c) (critical (k + 1) c)
          ≤ dist (critical (i + 1) c) c + dist c (critical (k + 1) c) := dist_triangle _ _ _
        _ = dist (critical (i + 1) c) c + dist (critical (k + 1) c) c := by rw [dist_comm c]
        _ = ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by rw [square_distance, square_distance]
    have hRK : C ^ 2 + 1 ≤ K * ‖dyn c (k + 1)‖ :=
      hCK.trans (mul_le_mul_of_nonneg_left hdyn hK0)
    have hd : dist (critical (i + 1) c) (critical (k + 1) c) ≤
        K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
      calc dist (critical (i + 1) c) (critical (k + 1) c)
          ≤ ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := htri
        _ ≤ (C ^ 2 + 1) * ‖critical k c‖ ^ 2 := by nlinarith
        _ ≤ (K * ‖dyn c (k + 1)‖) * ‖critical k c‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hRK (sq_nonneg _)
        _ = K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by ring
    have hd' : dist (critical (i + 1) c) (critical (k + 1) c) ≤
        K * dist (critical (k + 1) c) c * ‖dyn c (k + 1)‖ := by
      rwa [square_distance]
    have hdi : δ₀ / A ≤ ‖dyn c (i + 1)‖ := by
      rw [div_le_iff₀ hA]
      have := hS (i + 1) (by omega) hd'
      linarith
    obtain ⟨_, hsqrt_dyn, hcap_dyn⟩ := hinner hna hA hsh hS hik hd
    have hsqrt : Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ := by
      have hmono : Real.sqrt (δ₀ / (4 * A * A')) ≤ Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hdyn (by positivity))
      exact (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)).trans hsqrt_dyn
    have hcap : Weight.term c k i ≤ 4 * A ^ 2 * A' / δ₀ ^ 2 := by
      have h1 : Weight.term c k i ≤ 4 * A ^ 2 * A' / ‖dyn c (k + 1)‖ ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < ‖dyn c (k + 1)‖ ^ 2)).mpr (by linarith)
      have hsq_dyn : δ₀ ^ 2 ≤ ‖dyn c (k + 1)‖ ^ 2 := pow_le_pow_left₀ hδ₀.le hdyn 2
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_dyn)
    exact ⟨hdi, hsqrt, hcap⟩
  have hcard : S.card ≤ M := by
    refine hcnt hinf hsh (fun i hiS ↦ ?_)
    have hmem_i := hmem i hiS
    rw [Finset.mem_filter, Finset.mem_range] at hiS
    exact ⟨hiS.1.le, hiS.2, hmem_i.1⟩
  have hsum_cap : (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) := by
    calc ∑ i ∈ S, Weight.term c k i
        ≤ ∑ _i ∈ S, (4 * A ^ 2 * A' / δ₀ ^ 2) :=
          Finset.sum_le_sum fun i hiS ↦ (hmem i hiS).2.2
      _ = (S.card : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) := by simp
      _ ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have hsplit : Weight.energy c k =
      (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
    unfold Weight.energy
    have hSout : Sout = (Finset.range k).filter (fun i ↦ ¬ ‖critical i c‖ ≤ C * ‖critical k c‖) := by
      ext i
      simp [Sout, not_le]
    rw [hSout]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range k)
      (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖) (fun i ↦ Weight.term c k i)).symm
  have hle_total : Weight.energy c k ≤
      (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) + ∑ i ∈ Sout, Weight.term c k i := by
    linarith
  exact ⟨hcard, hmem, hsum_cap, hsplit, hle_total⟩

/-! ### 4. Unconditional `Sweep.finite` strong/weak ball-energy decomposition -/

/-- Unconditional `Sweep.finite` strong/weak ball-energy decomposition at every `Shielded c k B`
scale (requiring neither `Local.Scaled` nor `¬Ample c`): the `C`-ball `S` splits into at most `N`
strong returns `S ∩ J` (each bounded away from `0` with total `Weight.energy` contribution
`≤ N * (4 * A' / θ ^ 2)`) and weak returns `S \ J`, every one of which is `q`-deeply split by one
of at most `M` strong early returns `m ∈ I` and satisfies
`δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem sweep_finite_ball_energy_split_decomposition {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ∃ T δ A' : ℝ, ∃ M : ℕ, 1 ≤ T ∧ 0 < δ ∧ 1 ≤ A' ∧ ∀ q : ℕ, ∃ θ : ℝ, ∃ N : ℕ, 0 < θ ∧
      ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
        ∃ I J : Finset ℕ, I.card ≤ M ∧ J.card ≤ N ∧
          (∀ m ∈ I, m ≤ k ∧ ‖critical m c‖ ≤ T * C * ‖critical k c‖ ∧ δ ≤ ‖dyn c (m + 1)‖ ∧
            (m < k → Real.sqrt (δ / (4 * A')) * ‖critical k c‖ ≤ ‖critical m c‖ ∧
              Weight.term c k m ≤ 4 * A' / δ ^ 2)) ∧
          (∀ n ∈ J, n ≤ k ∧ ‖critical n c‖ ≤ C * ‖critical k c‖ ∧ θ ≤ ‖dyn c (n + 1)‖ ∧
            (n < k → Real.sqrt (θ / (4 * A')) * ‖critical k c‖ ≤ ‖critical n c‖ ∧
              Weight.term c k n ≤ 4 * A' / θ ^ 2)) ∧
          (∑ n ∈ ((Finset.range k).filter (fun n ↦ ‖critical n c‖ ≤ C * ‖critical k c‖)) ∩ J,
              Weight.term c k n) ≤ (N : ℝ) * (4 * A' / θ ^ 2) ∧
          ∀ n ≤ k, ‖critical n c‖ ≤ C * ‖critical k c‖ → n ∉ J →
            ∃ m ∈ I, q * (m + 1) ≤ n + 1 ∧ ∃ i < n, i + 1 = n - m ∧
              RigidReturn.Sweep.Split c n m i T δ ∧
              δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ∧
              ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := by
  obtain ⟨T, δ, M, hT, hδ, hfin⟩ := RigidReturn.Sweep.finite hB hC
  obtain ⟨A', hA', hcap_floor⟩ := inner_ball_and_weightTerm_cap_of_shielded_dyn_floor hB
  have hB' : 1 ≤ C ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hB
  obtain ⟨_, _, hpin'⟩ := split_pinning_of_shielded hB'
  have hTpos : 0 < T := by linarith
  refine ⟨T, δ, A', M, hT, hδ, hA', fun q ↦ ?_⟩
  obtain ⟨θ, N, hθ, hq⟩ := hfin q
  refine ⟨θ, N, hθ, fun {c k} hinf hsh ↦ ?_⟩
  obtain ⟨I, J, hIcard, hJcard, hI, hJ, hweak⟩ := hq hinf hsh
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hI' : ∀ m ∈ I, m ≤ k ∧ ‖critical m c‖ ≤ T * C * ‖critical k c‖ ∧ δ ≤ ‖dyn c (m + 1)‖ ∧
      (m < k → Real.sqrt (δ / (4 * A')) * ‖critical k c‖ ≤ ‖critical m c‖ ∧
        Weight.term c k m ≤ 4 * A' / δ ^ 2) := by
    intro m hmI
    obtain ⟨hmk, hcm, hdm⟩ := hI m hmI
    exact ⟨hmk, hcm, hdm, fun hlt ↦ hcap_floor hna hsh hlt hδ hdm⟩
  have hJ' : ∀ n ∈ J, n ≤ k ∧ ‖critical n c‖ ≤ C * ‖critical k c‖ ∧ θ ≤ ‖dyn c (n + 1)‖ ∧
      (n < k → Real.sqrt (θ / (4 * A')) * ‖critical k c‖ ≤ ‖critical n c‖ ∧
        Weight.term c k n ≤ 4 * A' / θ ^ 2) := by
    intro n hnJ
    obtain ⟨hnk, hcn, hdn⟩ := hJ n hnJ
    exact ⟨hnk, hcn, hdn, fun hlt ↦ hcap_floor hna hsh hlt hθ hdn⟩
  have hsumJ : (∑ n ∈ ((Finset.range k).filter (fun n ↦ ‖critical n c‖ ≤ C * ‖critical k c‖)) ∩ J,
      Weight.term c k n) ≤ (N : ℝ) * (4 * A' / θ ^ 2) := by
    set SJ := ((Finset.range k).filter (fun n ↦ ‖critical n c‖ ≤ C * ‖critical k c‖)) ∩ J
    have hSJ_card : SJ.card ≤ N := (Finset.card_le_card Finset.inter_subset_right).trans hJcard
    calc ∑ n ∈ SJ, Weight.term c k n
        ≤ ∑ _n ∈ SJ, (4 * A' / θ ^ 2) := by
          refine Finset.sum_le_sum fun n hnSJ ↦ ?_
          have hn1 : n < k := by
            have := (Finset.mem_filter.mp (Finset.mem_inter.mp hnSJ).1).1
            exact Finset.mem_range.mp this
          have hn2 : n ∈ J := (Finset.mem_inter.mp hnSJ).2
          exact ((hJ' n hn2).2.2.2 hn1).2
      _ = (SJ.card : ℝ) * (4 * A' / θ ^ 2) := by simp
      _ ≤ (N : ℝ) * (4 * A' / θ ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSJ_card) (by positivity)
  refine ⟨I, J, hIcard, hJcard, hI', hJ', hsumJ, fun n hnk hcn hnJ ↦ ?_⟩
  obtain ⟨m, hmI, hmq, i, hsp⟩ := hweak n hnk hcn hnJ
  have hsh_n : Shielded c n (C ^ 2 * B) := RigidReturn.Sweep.inherited hsh hnk hcn
  obtain ⟨hi, _, _, _, _, _, _, hlo, hle, _⟩ := hpin' hna hsh_n hTpos hδ hsp
  exact ⟨m, hmI, hmq, i, hi, hsp.time, hsp, hlo, hle⟩

/-! ### 5. Unconditional `Span.shielded_samples` ball-cap / small-`dyn` dichotomy -/

/-- Unconditional `Span.shielded_samples` ball-cap / small-`dyn` dichotomy: for every `C ≥ 1` and
`δ₀ > 0`, every `InfiniteReturns c` has infinitely many `Shielded` + `Local.Scaled` scales where
either `‖dyn c (k + 1)‖ < δ₀` OR the entire `C`-ball `S` has uniformly bounded cardinality
`S.card ≤ M`, uniform derivative floor `δ₀ / A ≤ ‖dyn c (i + 1)‖`, uniform inner-ball exclusion,
and uniformly capped `Weight.energy` contribution `≤ M * (4 * A ^ 2 * A' / δ₀ ^ 2)`. -/
public theorem unconditional_shielded_samples_ball_cap_or_small_dyn :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ C δ₀ : ℝ, 1 ≤ C → 0 < δ₀ →
      ∃ K B A' : ℝ, ∃ M : ℕ, 1 ≤ K ∧ 1 ≤ B ∧ 1 ≤ A' ∧
        ∀ c : ℂ, InfiniteReturns c → ∀ ε : ℝ, 0 < ε →
          ∃ᶠ k : ℕ in atTop,
            ‖critical k c‖ < ε ∧
            ‖dyn c (k + 1)‖ ≤ A ∧
            Local.Scaled c (k + 1) A K ∧
            Shielded c k B ∧
            (‖dyn c (k + 1)‖ < δ₀ ∨
              (let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
               S.card ≤ M ∧
               (∀ i ∈ S,
                 δ₀ / A ≤ ‖dyn c (i + 1)‖ ∧
                 Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖) ∧
               (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2))) := by
  obtain ⟨A, hA, hsamples⟩ := Span.shielded_samples
  have hApos : 0 < A := by linarith
  refine ⟨A, hA, fun C δ₀ hC hδ₀ ↦ ?_⟩
  let K := max 1 ((C ^ 2 + 1) / δ₀)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hCK : C ^ 2 + 1 ≤ K * δ₀ := by
    have h1 : (C ^ 2 + 1) / δ₀ ≤ K := le_max_right _ _
    exact (div_le_iff₀ hδ₀).mp h1
  obtain ⟨B, hB, hfreq⟩ := hsamples K (by linarith)
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hApos hδ₀
  refine ⟨K, B, A', M, hK1, hB, hA', fun c hinf ε hε ↦ ?_⟩
  refine (hfreq c hinf ε hε).mono fun k hk ↦ ?_
  obtain ⟨hck, hdyn, hS, hsh⟩ := hk
  refine ⟨hck, hdyn, hS, hsh, ?_⟩
  by_cases hsmall : ‖dyn c (k + 1)‖ < δ₀
  · exact Or.inl hsmall
  · push Not at hsmall
    right
    obtain ⟨hcard, hmem, hsum, _, _⟩ := hcap hinf hsh hS hsmall hCK
    exact ⟨hcard, fun i hi ↦ ⟨(hmem i hi).1, (hmem i hi).2.1⟩, hsum⟩

/-! ### 6. Zero-area criteria and obstructions on `¬Ample c` -/

/-- On `¬Ample c`, every fixed-gain proximity drop at a `Shielded` scale eventually forces a
`q`-deep `Split` and a uniform lower bound `δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem fixed_gain_dyn_mul_weightEnergy_floor_of_not_ample {B ε : ℝ} {q j : ℕ}
    (hB : 1 ≤ B) (hε : 0 < ε) (hj : 0 < j) :
    ∃ T δ A' : ℝ, 1 ≤ T ∧ 0 < δ ∧ 1 ≤ A' ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1 + ε) * proximity c (j * (n + 1) - 1) ≤ proximity c (n - 1) →
        ∃ m i : ℕ, m < n ∧ i < n ∧ i + 1 = n - m ∧ q * (m + 1) ≤ n + 1 ∧
          Real.sqrt (δ / (4 * A')) * ‖critical n c‖ ≤ ‖critical m c‖ ∧
          δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ∧
          ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := by
  obtain ⟨T, δ, hT, hδ, hfg⟩ := RigidReturn.Sweep.fixed_gain hB q hε hj
  obtain ⟨A', hA', hpin⟩ := split_pinning_of_shielded hB
  have hTpos : 0 < T := by linarith
  refine ⟨T, δ, A', hT, hδ, hA', fun {c} hinf hnot ↦ ?_⟩
  filter_upwards [hfg hinf hnot] with n hn hsh hdrop
  obtain ⟨m, hmq, i, hsp⟩ := hn hsh hdrop
  obtain ⟨hi, hm_sqrt, _, _, _, _, _, hlo, hle, _⟩ :=
    hpin hinf.exceptional_mem.2 hsh hTpos hδ hsp
  exact ⟨m, i, hsp.prior, hi, hsp.time, hmq, hm_sqrt, hlo, hle⟩

/-- Zero-area / `Ample` criterion: if `‖dyn c (n + 1)‖ * Weight.energy c n` drops arbitrarily small
infinitely often at `Shielded` fixed-gain proximity-drop scales, then `Ample c`. -/
public theorem ample_of_frequently_shielded_fixed_gain_small_dyn_mul_weightEnergy
    {c : ℂ} {B ε : ℝ} {j : ℕ}
    (hinf : InfiniteReturns c) (hB : 1 ≤ B) (hε : 0 < ε) (hj : 0 < j)
    (hsmall : ∀ c₀ : ℝ, 0 < c₀ → ∃ᶠ n in atTop,
      Shielded c n B ∧
      (1 + ε) * proximity c (j * (n + 1) - 1) ≤ proximity c (n - 1) ∧
      ‖dyn c (n + 1)‖ * Weight.energy c n < c₀) :
    Ample c := by
  by_contra hnot
  obtain ⟨T, δ, _, hT, hδ, _, hev⟩ :=
    fixed_gain_dyn_mul_weightEnergy_floor_of_not_ample hB hε hj (q := 0)
  have hc₀ : 0 < δ / T ^ 2 := by positivity
  obtain ⟨n, ⟨hsh, hdrop, hlt⟩, hn⟩ := ((hsmall (δ / T ^ 2) hc₀).and_eventually (hev hinf hnot)).exists
  obtain ⟨_, _, _, _, _, _, _, hlo, hle⟩ := hn hsh hdrop
  linarith

/-- Planar measure zero for `InfiniteReturns` parameters whose `‖dyn c (n + 1)‖ * Weight.energy c n`
drops arbitrarily small infinitely often at `Shielded` fixed-gain proximity-drop scales. -/
public theorem infiniteReturns_shielded_fixed_gain_small_dyn_mul_weightEnergy_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ B ε : ℝ, ∃ j : ℕ, 1 ≤ B ∧ 0 < ε ∧ 0 < j ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∃ᶠ n in atTop,
        Shielded c n B ∧
        (1 + ε) * proximity c (j * (n + 1) - 1) ≤ proximity c (n - 1) ∧
        ‖dyn c (n + 1)‖ * Weight.energy c n < c₀} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, B, ε, j, hB, hε, hj, hsmall⟩ ↦ ?_)
    infiniteReturns_ample_null
  exact ⟨hinf, ample_of_frequently_shielded_fixed_gain_small_dyn_mul_weightEnergy hinf hB hε hj hsmall⟩

/-- Bridging `TimeGap.all_last` with `weightTerm_ge_of_shielded`: if `InfiniteReturns c` has no
`Landing.Supply c A`, then for every `m > 0`, eventually every `Shielded c n B` scale has a late
return `i < n` with `m * (n - i) < n + 1`, `‖critical i c‖ ≤ T * ‖critical n c‖`, and
`1 / (4 * A' * T ^ 4) ≤ Weight.term c n i`. -/
public theorem timeGap_no_supply_late_weightTerm_floor {B : ℝ} (hB : 1 ≤ B) :
    ∃ T A' : ℝ, 1 ≤ T ∧ 1 ≤ A' ∧ ∀ {c : ℂ}, InfiniteReturns c →
      (¬∃ A : ℝ, 0 < A ∧ Ramified.Landing.Supply c A) →
      ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop, Shielded c n B →
        ∃ i < n, m * (n - i) < n + 1 ∧ ‖critical i c‖ ≤ T * ‖critical n c‖ ∧
          1 / (4 * A' * T ^ 4) ≤ Weight.term c n i := by
  obtain ⟨T, hT, hlast⟩ := TimeGap.all_last hB
  obtain ⟨A', hA', hge⟩ := weightTerm_ge_of_shielded hB
  have hTpos : 0 < T := by linarith
  have h4A' : 0 < 4 * A' := by positivity
  refine ⟨T, A', hT, hA', fun {c} hinf hnosup m hm ↦ ?_⟩
  filter_upwards [hlast hinf hnosup m hm] with n hn hsh
  obtain ⟨i, hi, hgap, hci⟩ := hn hsh
  have hci_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hinf.exceptional_mem.2 i)
  have hinv : 1 / T ≤ ‖critical n c‖ / ‖critical i c‖ := by
    rw [div_le_div_iff₀ hTpos hci_pos]
    linarith
  have hpow : (1 / T) ^ 4 ≤ (‖critical n c‖ / ‖critical i c‖) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hinv 4
  have hterm : 1 / (4 * A' * T ^ 4) ≤ Weight.term c n i := by
    calc 1 / (4 * A' * T ^ 4)
        = (1 / T) ^ 4 / (4 * A') := by ring
      _ ≤ (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * A') :=
          div_le_div_of_nonneg_right hpow h4A'.le
      _ ≤ Weight.term c n i := hge hinf.exceptional_mem.2 hsh i hi
  exact ⟨i, hi, hgap, hci, hterm⟩

/-- Planar measure zero for `InfiniteReturns` parameters with frequent `Shielded` positive
`Contacts.gain` (via `PhaseTube.coverage`). -/
public theorem infiniteReturns_shielded_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧
      ∃ᶠ n in atTop, Shielded c n B ∧ δ ≤ Contacts.gain c n} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, B, δ, hB, hδ, hfreq⟩ ↦ ?_) infiniteReturns_ample_null
  exact ⟨hinf, PhaseTube.coverage hinf.exceptional_mem hB hδ hfreq⟩

end MandelbrotArea.Periods
