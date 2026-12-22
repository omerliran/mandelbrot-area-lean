module

public import MandelbrotArea.QuadTransferOuterTailBridge
public import MandelbrotArea.RimReturnGapFactorUniform
public import MandelbrotArea.LandingFailure
public import MandelbrotArea.RescaleLongWindow
public import MandelbrotArea.RescaleRetreatSmall
public import MandelbrotArea.RescaleRetreatFamilies
public import MandelbrotArea.RescaleRetreatPrior
public import MandelbrotArea.RescaleRetreatCount
public import MandelbrotArea.RescaleSuffixTubeWindow
public import MandelbrotArea.PrecriticalLandingsBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Synchronized Obstructions, Retreat/SuffixTube-to-Branch-(a) Forcing, and Simultaneous Small-`dyn` Pinning

This module advances both targets of Pass 20 toward closing
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **Unconditional `Synchronized` + `slow_windows` & `all_passages` zero-area criteria**:
   - Combines `RimReturnGapFactorUniform.Factor.synchronized` with `RescaleLongWindow.slow_windows`
     into a single unconditional obstruction package on `InfiniteReturns c ∧ ¬Ample c`.
   - Extracts planar zero-area criteria from `LandingFailure.all_passages` (slow `Previous`
     passages without `Slow ∧ Both`) and `RescaleLongWindow.long_coverage`.

2. **Retreat / SuffixTube → Branch (a) forcing**:
   - Lifts `Retreat.low_disks`, `SuffixTube.weak`, and `Retreat.low_both` contrapositively to
     Branch (a) (`K < ‖dyn c (k + 1)‖`, uniform `C`-ball cardinality cap `S.card ≤ M`, bounded
     `S`-energy, and `Weight.energy` isolated to `Sout`).

3. **Sharp 2-way `Shielded + Local.Scaled` dichotomy & simultaneous small-`dyn` explosion**:
   - At any `Shielded c k B` + `Local.Scaled c (k + 1) A K₁` scale (`C ^ 2 + 1 ≤ K₁ * δ₀`),
     either Branch (a) (`δ₀ ≤ ‖dyn c (k + 1)‖` with `C`-ball cap & energy isolation) holds, OR
     Branch (b) (`‖dyn c (k + 1)‖ ≤ δ₀`) simultaneously forces `N` `Crowd.Disks` inside
     `18 * ‖critical k c‖ ^ 2`, `SuffixTube.weak` on `dist y c = 8 * ‖critical k c‖ ^ 2` for
     every `(1 + δ)`-excursion suffix `j ≤ k`, AND `q`-deep `Split` pinning on `Weight.energy`.
   - On `InfiniteReturns c ∧ ¬Ample c`, fuses Pass 19's unbounded `‖dyn‖ * Weight.term` explosion
     with `Retreat.low_disks` and `SuffixTube.weak` at every late shielded small-`dyn` fixed-gain
     scale, and pairs `Retreat.families` with the Branch (a) outer-tail `FoldScale.rate` floor.
   - Adds planar zero-area criteria from `Retreat.prior_coverage` and `Retreat.count_coverage`.
-/

open Set Filter Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Growth
open Renorm.Contraction.Carve
open Renorm.Contraction.Carve.Clearance
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing
open Ramified.Landing.FullPull
open Ramified.Landing.FullPull.Gap

/-! ### 1. Unconditional `Synchronized` + `slow_windows` & `all_passages` zero-area criteria -/

/-- Unconditional simultaneous `Landing.Synchronized` and `Span.slow_windows` obstruction on
`InfiniteReturns c ∧ ¬Ample c`. -/
public theorem synchronized_and_slow_windows_of_not_ample :
    ∃ (A_sync A_win : ℝ), 0 < A_sync ∧ 1 ≤ A_win ∧
      ∀ δ : ℝ, 0 < δ → ∃ B ε₀ : ℝ, 1 ≤ B ∧ 0 < ε₀ ∧
        ∀ c : ℂ, InfiniteReturns c → ¬Ample c →
          Synchronized c A_sync ∧
          ∀ r : ℝ, 0 < r →
            ∃ᶠ n : ℕ in atTop,
              ‖critical n c‖ < r ∧
              ‖dyn c (n + 1)‖ ≤ A_win ∧
              Shielded c n B ∧
              ∀ m : ℕ, 6 ^ m * ‖critical n c‖ ≤ ε₀ →
                proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m) := by
  obtain ⟨A_sync, hAs, hsync⟩ := RigidReturn.Factor.synchronized
  obtain ⟨A_win, hAw, hwin⟩ := Span.slow_windows
  refine ⟨A_sync, A_win, hAs, hAw, fun δ hδ ↦ ?_⟩
  obtain ⟨B, ε₀, hB, hε₀, hwinδ⟩ := hwin δ hδ
  exact ⟨B, ε₀, hB, hε₀, fun c hinf hna ↦ ⟨hsync c hinf hna, hwinδ c hinf hna⟩⟩

/-- From `LandingFailure.all_passages`: if an `InfiniteReturns c` parameter has arbitrarily small
`Previous c k q (2 * size c q)` passages with bounded derivative growth `‖dyn c q‖ ≤ A * ‖dyn c k‖`
and no `Slow ∧ Both` witness at depth `q - k`, then `Ample c`. -/
public theorem ample_of_frequently_slow_passage_no_both {c : ℂ} (hinf : InfiniteReturns c)
    {A ε : ℝ} {N : ℕ} (hA : 0 < A) (hε : 0 < ε)
    (hpass : ∀ r : ℝ, 0 < r → ∃ k q : ℕ,
      Previous c k q (2 * size c q) ∧
      size c q < r ∧
      ‖dyn c q‖ ≤ A * ‖dyn c k‖ ∧
      ∀ z : ℂ, ‖z‖ ≤ 6 * 10 ^ 60 * size c q →
        Ramified.Slow c z (q - k) (24 * 10 ^ 60 * A) 12 →
        ¬Both c z (q - k) N ε) :
    Ample c := by
  by_contra hna
  obtain ⟨r, hr, hall⟩ := all_passages hinf hna hA N hε
  obtain ⟨k, q, hprev, hsz, hdyn, hno⟩ := hpass r hr
  rcases hall hprev hsz with hgt | ⟨z, hz, hslow, hboth⟩
  · exact hgt.not_ge hdyn
  · exact hno z hz hslow hboth

/-- Planar zero-area criterion from `LandingFailure.all_passages`: the set of `InfiniteReturns c`
parameters admitting arbitrarily small bounded-derivative `Previous` passages without `Slow ∧ Both`
has planar Lebesgue measure zero. -/
public theorem infiniteReturns_slow_passage_no_both_null {A ε : ℝ} {N : ℕ}
    (hA : 0 < A) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ r : ℝ, 0 < r → ∃ k q : ℕ,
        Previous c k q (2 * size c q) ∧
        size c q < r ∧
        ‖dyn c q‖ ≤ A * ‖dyn c k‖ ∧
        ∀ z : ℂ, ‖z‖ ≤ 6 * 10 ^ 60 * size c q →
          Ramified.Slow c z (q - k) (24 * 10 ^ 60 * A) 12 →
          ¬Both c z (q - k) N ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, ample_of_frequently_slow_passage_no_both hc.1 hA hε hc.2⟩

/-- Planar zero-area criterion from `RescaleLongWindow.long_coverage`. -/
public theorem infiniteReturns_long_window_drop_null {δ : ℝ} (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ A B ε : ℝ, 1 ≤ A → 1 ≤ B → 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < r → ‖dyn c (n + 1)‖ ≤ A → Shielded c n B →
          ∃ m : ℕ, 6 ^ m * ‖critical n c‖ ≤ ε ∧
            (1 + δ) * proximity c (n + 1 + m) ≤ proximity c (n - 1)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, Span.long_coverage hc.1 hδ hc.2⟩

/-! ### 2. Retreat and SuffixTube → Branch (a) forcing -/

/-- Absence of `N` `Crowd.Disks` inside `18 * ‖critical k c‖ ^ 2` at a `Shielded c k B` scale
forces Branch (a): `K < ‖dyn c (k + 1)‖`, uniform `C`-ball cardinality cap `S.card ≤ M`, bounded
`S`-energy, and `Weight.energy` isolated to `Sout`. -/
public theorem branch_a_of_shielded_no_crowd_disks {B C A : ℝ} {N : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) :
    ∃ (σ K : ℝ) (M : ℕ) (A' : ℝ), 0 < σ ∧ 0 < K ∧ 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
      InfiniteReturns c → Shielded c k B →
      (¬∃ F : Fin N → ℂ,
        Span.Crowd.Disks c k N (σ * ‖critical k c‖ ^ 2) (18 * ‖critical k c‖ ^ 2) F) →
      Local.Scaled c (k + 1) A K₁ → C ^ 2 + 1 ≤ K₁ * K →
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      K < ‖dyn c (k + 1)‖ ∧
      S.card ≤ M ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / K ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
  obtain ⟨σ, K, hσ, hK, hdisks⟩ := Span.Retreat.low_disks hB N
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hK
  refine ⟨σ, K, M, A', hσ, hK, hA', fun {c k K₁} hinf hsh hno hsc hK₁ ↦ ?_⟩
  have hdyn_gt : K < ‖dyn c (k + 1)‖ := by
    by_contra! hle
    exact hno (hdisks hinf.exceptional_mem.2 hsh hle)
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hdyn_gt.le hK₁
  exact ⟨hdyn_gt, hcard, hsum, hsplit.1⟩

/-- Failure of `SuffixTube.weak` at a `Shielded c k B` scale forces Branch (a):
`K < ‖dyn c (k + 1)‖`, uniform `C`-ball cardinality cap `S.card ≤ M`, bounded `S`-energy, and
`Weight.energy` isolated to `Sout`. -/
public theorem branch_a_of_shielded_no_suffixTube_weak {B C A ε δ : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ (K : ℝ) (M : ℕ) (A' : ℝ), 0 < K ∧ 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
      InfiniteReturns c → Shielded c k B →
      (¬∃ y : ℂ, dist y c = 8 * ‖critical k c‖ ^ 2 ∧
        ClusterPath.LinkedRoots c y k B ε ∧
        ∀ j ≤ k,
          (∀ i, j ≤ i → i < k → (1 + δ) * ‖critical k c‖ ≤ ‖critical i c‖) →
          Span.Retreat.Linked c y k j B ε) →
      Local.Scaled c (k + 1) A K₁ → C ^ 2 + 1 ≤ K₁ * K →
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      K < ‖dyn c (k + 1)‖ ∧
      S.card ≤ M ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / K ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
  obtain ⟨K, hK, hweak⟩ := Span.SuffixTube.weak hB hε hε1 hδ
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hK
  refine ⟨K, M, A', hK, hA', fun {c k K₁} hinf hsh hno hsc hK₁ ↦ ?_⟩
  have hdyn_gt : K < ‖dyn c (k + 1)‖ := by
    by_contra! hle
    exact hno (hweak hinf.exceptional_mem.2 hsh hle)
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hdyn_gt.le hK₁
  exact ⟨hdyn_gt, hcard, hsum, hsplit.1⟩

/-- Failure of `Retreat.low_both` at a `Shielded c k B` scale (`m < k`, `‖critical k c‖ ≤ R`)
forces Branch (a): `K < ‖dyn c (k + 1)‖`, uniform `C`-ball cardinality cap `S.card ≤ M`, bounded
`S`-energy, and `Weight.energy` isolated to `Sout`. -/
public theorem branch_a_of_shielded_no_low_both {B C A ε : ℝ} {m : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (R K : ℝ) (M : ℕ) (A' : ℝ), 0 < R ∧ 0 < K ∧ 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
      InfiniteReturns c → Shielded c k B → m < k → ‖critical k c‖ ≤ R →
      (¬∃ y : ℂ, dist y c = 8 * ‖critical k c‖ ^ 2 ∧
        ClusterPath.LinkedRoots c y k B ε ∧
        Span.Retreat.Linked c y k (k - m) B ε) →
      Local.Scaled c (k + 1) A K₁ → C ^ 2 + 1 ≤ K₁ * K →
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      K < ‖dyn c (k + 1)‖ ∧
      S.card ≤ M ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / K ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
  obtain ⟨R, K, hR, hK, hboth⟩ := Span.Retreat.low_both m hB hε hε1
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hK
  refine ⟨R, K, M, A', hR, hK, hA', fun {c k K₁} hinf hsh hmk hck hno hsc hK₁ ↦ ?_⟩
  have hdyn_gt : K < ‖dyn c (k + 1)‖ := by
    by_contra! hle
    exact hno (hboth hinf.exceptional_mem hsh hmk hck hle)
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hdyn_gt.le hK₁
  exact ⟨hdyn_gt, hcard, hsum, hsplit.1⟩

/-! ### 3. Sharp 2-way `Shielded + Local.Scaled` dichotomy and simultaneous small-`dyn` explosion -/

/-- Sharp unconditional 2-way dichotomy at any `Shielded c k B` + `Local.Scaled c (k + 1) A K₁`
scale (`C ^ 2 + 1 ≤ K₁ * δ₀`):
- **Branch (a)** (`δ₀ ≤ ‖dyn c (k + 1)‖`): uniform `C`-ball cardinality cap `S.card ≤ M`, bounded
  `S`-energy, and `Weight.energy` isolated to `Sout`; OR
- **Branch (b)** (`‖dyn c (k + 1)‖ ≤ δ₀`): simultaneously `N` `Crowd.Disks` inside
  `18 * ‖critical k c‖ ^ 2`, `SuffixTube.weak` on `dist y c = 8 * ‖critical k c‖ ^ 2` for every
  `(1 + δ)`-excursion suffix `j ≤ k`, AND `q`-deep `Split` pinning on `Weight.energy c k`. -/
public theorem shielded_local_scaled_branch_a_or_retreat_pinning
    {B C A ε δ : ℝ} {N q : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ (δ₀ σ T δ_pin A' : ℝ) (M : ℕ),
      0 < δ₀ ∧ 0 < σ ∧ 1 ≤ T ∧ 0 < δ_pin ∧ 1 ≤ A' ∧
      ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
        InfiniteReturns c → Shielded c k B →
        Local.Scaled c (k + 1) A K₁ → C ^ 2 + 1 ≤ K₁ * δ₀ →
        let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
        let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
        (δ₀ ≤ ‖dyn c (k + 1)‖ ∧
          S.card ≤ M ∧
          (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) ∧
          Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i)) ∨
        (‖dyn c (k + 1)‖ ≤ δ₀ ∧
          (∃ F : Fin N → ℂ,
            Span.Crowd.Disks c k N (σ * ‖critical k c‖ ^ 2) (18 * ‖critical k c‖ ^ 2) F) ∧
          (∃ y : ℂ, dist y c = 8 * ‖critical k c‖ ^ 2 ∧
            ClusterPath.LinkedRoots c y k B ε ∧
            ∀ j ≤ k,
              (∀ i, j ≤ i → i < k → (1 + δ) * ‖critical k c‖ ≤ ‖critical i c‖) →
              Span.Retreat.Linked c y k j B ε) ∧
          (∃ m i : ℕ, m < k ∧ i < k ∧ i + 1 = k - m ∧ q * (m + 1) ≤ k + 1 ∧
            RigidReturn.Sweep.Split c k m i T δ_pin ∧
            δ_pin / T ^ 2 ≤ ‖dyn c (k + 1)‖ * Weight.term c k i ∧
            ‖dyn c (k + 1)‖ * Weight.term c k i ≤ ‖dyn c (k + 1)‖ * Weight.energy c k ∧
            δ_pin / (T ^ 2 * δ₀) ≤ Weight.energy c k)) := by
  obtain ⟨σ, K_disks, hσ, hKd, hdisks⟩ := Span.Retreat.low_disks hB N
  obtain ⟨K_weak, hKw, hweak⟩ := Span.SuffixTube.weak hB hε hε1 hδ
  obtain ⟨T, δ_pin, A_pin, hT, hδp, _, hpin_all⟩ :=
    unconditional_small_dyn_late_weightTerm_floor hB
  obtain ⟨θ, hθ, hpin⟩ := hpin_all q
  let δ₀ : ℝ := min (min K_disks K_weak) θ
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hKd hKw) hθ
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hδ₀
  refine ⟨δ₀, σ, T, δ_pin, A', M, hδ₀, hσ, hT, hδp, hA', fun {c k K₁} hinf hsh hsc hK₁ ↦ ?_⟩
  by_cases hge : δ₀ ≤ ‖dyn c (k + 1)‖
  · left
    obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hge hK₁
    exact ⟨hge, hcard, hsum, hsplit.1⟩
  · right
    have hle : ‖dyn c (k + 1)‖ ≤ δ₀ := le_of_not_ge hge
    have hle_d : ‖dyn c (k + 1)‖ ≤ K_disks :=
      hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hle_w : ‖dyn c (k + 1)‖ ≤ K_weak :=
      hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hle_θ : ‖dyn c (k + 1)‖ ≤ θ := hle.trans (min_le_right _ _)
    obtain ⟨m, i, hm, hi, htime, hqm, hsp, _, hlo, hle_e, _⟩ := hpin hinf hsh hle_θ
    have henergy : δ_pin / (T ^ 2 * δ₀) ≤ Weight.energy c k := by
      have he0 : 0 ≤ Weight.energy c k := by
        unfold Weight.energy
        exact Finset.sum_nonneg fun j _ ↦ by unfold Weight.term; positivity
      have h1 : δ_pin / T ^ 2 ≤ δ₀ * Weight.energy c k :=
        (hlo.trans hle_e).trans (mul_le_mul_of_nonneg_right hle he0)
      rw [div_le_iff₀ (by positivity : 0 < T ^ 2 * δ₀)]
      have h2 := (div_le_iff₀ (by positivity : 0 < T ^ 2)).mp h1
      linarith
    exact ⟨hle, hdisks hinf.exceptional_mem.2 hsh hle_d,
      hweak hinf.exceptional_mem.2 hsh hle_w,
      ⟨m, i, hm, hi, htime, hqm, hsp, hlo, hle_e, henergy⟩⟩

/-- Simultaneous small-`dyn` fixed-gain explosion + Retreat + SuffixTube on `¬Ample c`:
for any `InfiniteReturns c` with `¬Ample c` and arbitrary `M, ε, R > 0`, `B ≥ 1`, `N : ℕ`,
`ε' ∈ (0, 1]`, `δ' > 0`, there exist `δ > 0` and `σ > 0` such that eventually at every
`Shielded c n B` scale with `‖dyn c (n + 1)‖ ≤ δ` and `ε ≤ Contacts.gain c n`, ALL THREE
obstructions hold simultaneously:
1. unbounded `M < ‖dyn c (n + 1)‖ * Weight.term c n m ≤ ‖dyn c (n + 1)‖ * Weight.energy c n` in the
   tight shell `‖critical m c‖ ^ 2 ≤ (1 + R) * ‖critical n c‖ ^ 2`;
2. `N` `Crowd.Disks` inside `18 * ‖critical n c‖ ^ 2`; and
3. `SuffixTube.weak` on `dist y c = 8 * ‖critical n c‖ ^ 2` for every `(1 + δ')`-excursion suffix. -/
public theorem small_dyn_fixed_gain_explosion_and_retreat_of_not_ample
    {c : ℂ} (hinf : InfiniteReturns c) (hamp : ¬Ample c)
    {M ε R B ε' δ' : ℝ} {N : ℕ}
    (hM : 0 < M) (hε : 0 < ε) (hR : 0 < R)
    (hB : 1 ≤ B) (hε' : 0 < ε') (hε'1 : ε' ≤ 1) (hδ' : 0 < δ') :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      Shielded c n B → ‖dyn c (n + 1)‖ ≤ δ → ε ≤ Contacts.gain c n →
      (∃ m < n,
        dist (critical (m + 1) c) (critical (n + 1) c) ≤ R * ‖critical n c‖ ^ 2 ∧
        ‖critical m c‖ ^ 2 ≤ (1 + R) * ‖critical n c‖ ^ 2 ∧
        M < ‖dyn c (n + 1)‖ * Weight.term c n m ∧
        ‖dyn c (n + 1)‖ * Weight.term c n m ≤ ‖dyn c (n + 1)‖ * Weight.energy c n) ∧
      (∃ F : Fin N → ℂ,
        Span.Crowd.Disks c n N (σ * ‖critical n c‖ ^ 2) (18 * ‖critical n c‖ ^ 2) F) ∧
      (∃ y : ℂ, dist y c = 8 * ‖critical n c‖ ^ 2 ∧
        ClusterPath.LinkedRoots c y n B ε' ∧
        ∀ j ≤ n,
          (∀ i, j ≤ i → i < n → (1 + δ') * ‖critical n c‖ ≤ ‖critical i c‖) →
          Span.Retreat.Linked c y n j B ε') := by
  obtain ⟨δ₁, hδ₁, hev⟩ :=
    unbounded_dyn_mul_weightTerm_of_small_dyn_fixed_gain hinf.exceptional_mem hamp hM hε hR
  obtain ⟨σ, K_disks, hσ, hKd, hdisks⟩ := Span.Retreat.low_disks hB N
  obtain ⟨K_weak, hKw, hweak⟩ := Span.SuffixTube.weak hB hε' hε'1 hδ'
  refine ⟨min (min δ₁ K_disks) K_weak, σ, lt_min (lt_min hδ₁ hKd) hKw, hσ, ?_⟩
  refine hev.mono fun n hn hsh hdyn hgain ↦ ?_
  have h1 : ‖dyn c (n + 1)‖ ≤ δ₁ := hdyn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖dyn c (n + 1)‖ ≤ K_disks := hdyn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖dyn c (n + 1)‖ ≤ K_weak := hdyn.trans (min_le_right _ _)
  exact ⟨hn h1 hgain, hdisks hinf.exceptional_mem.2 hsh h2, hweak hinf.exceptional_mem.2 hsh h3⟩

/-! ### 4. Retreat families paired with Branch (a) outer-tail fold-rate floor & Retreat zero-area criteria -/

/-- Pairing `Retreat.families` with the Pass 19 Branch (a) outer-tail `FoldScale.rate` floor on
`InfiniteReturns c ∧ ¬Ample c`: along any proximity-drop subsequence `P` carrying `Shielded c n B`,
`Local.Scaled c (n + 1) A K₁` (`C ^ 2 + 1 ≤ K₁ * δ₀`), and a short-window proximity drop, there is
a single radius `A_fam ≥ 1` and universal constants `L ≥ 1`, `M : ℕ` such that for every `N`,
`∃ σ > 0`, for every `m`, frequently `P n` holds simultaneously with `Count c n (n - m) N B A_fam`,
`N` `Crowd.Disks` inside `(2 * A_fam + 2) * ‖critical n c‖ ^ 2`, AND either:
- **Branch (a)**: `δ₀ ≤ ‖dyn c (n + 1)‖` with outer-tail fold-rate floor
  `1 < L ^ (2 ^ M) * ∑ i ∈ Sout, ‖critical n c‖ ^ 2 * FoldScale.rate c i`, OR
- **Branch (b)**: `‖dyn c (n + 1)‖ < δ₀`. -/
public theorem retreat_families_and_outer_tail_dichotomy_of_not_ample
    {c : ℂ} (hinf : InfiniteReturns c) (hamp : ¬Ample c)
    {k : ℕ} {B δ C A δ₀ K₁ : ℝ} {P : ℕ → Prop}
    (hk : 0 < k) (hB : 1 ≤ B) (hδ : 0 < δ) (hC : 1 ≤ C) (hA : 0 < A) (hδ₀ : 0 < δ₀)
    (hK₁ : C ^ 2 + 1 ≤ K₁ * δ₀)
    (hP : ∃ᶠ n : ℕ in atTop, P n)
    (hPa : ∀ n : ℕ, P n →
      Shielded c n B ∧
      (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) ∧
      (∃ m' ≤ n, (1 + δ) * proximity c (n + 1 + m') ≤ proximity c n) ∧
      Local.Scaled c (n + 1) A K₁) :
    ∃ (A_fam L : ℝ) (M : ℕ), 1 ≤ A_fam ∧ 1 ≤ L ∧
      ∀ N : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∀ m : ℕ,
        ∃ᶠ n : ℕ in atTop,
          P n ∧
          Span.Retreat.Count c n (n - m) N B A_fam ∧
          (∃ F : Fin N → ℂ,
            Span.Crowd.Disks c n N (σ * ‖critical n c‖ ^ 2)
              ((2 * A_fam + 2) * ‖critical n c‖ ^ 2) F) ∧
          let Sout := (Finset.range n).filter (fun i ↦ C * ‖critical n c‖ < ‖critical i c‖)
          ((δ₀ ≤ ‖dyn c (n + 1)‖ ∧
            1 < L ^ (2 ^ M : ℕ) * ∑ i ∈ Sout, ‖critical n c‖ ^ 2 * FoldScale.rate c i ∧
            1 / (L ^ (2 ^ M : ℕ) * ‖critical n c‖ ^ 2) < ∑ i ∈ Sout, FoldScale.rate c i) ∨
            ‖dyn c (n + 1)‖ < δ₀) := by
  obtain ⟨A_fam, hAfam, hfam⟩ :=
    Span.Retreat.families hinf hamp hk hB hδ hP (fun n hn ↦ ⟨(hPa n hn).1, (hPa n hn).2.1⟩)
  obtain ⟨L, M, hL, hfloor⟩ :=
    outer_tail_foldRate_floor_of_branch_a_not_ample hδ hB hC hA hδ₀
  refine ⟨A_fam, L, M, hAfam, hL, fun N ↦ ?_⟩
  obtain ⟨σ, hσ, hfamN⟩ := hfam N
  refine ⟨σ, hσ, fun m ↦ ?_⟩
  refine ((hfamN m).and_eventually (hfloor hinf hamp)).mono fun n ⟨⟨hPn, hcnt, hdisks⟩, hfl⟩ ↦ ?_
  refine ⟨hPn, hcnt, hdisks, ?_⟩
  by_cases hge : δ₀ ≤ ‖dyn c (n + 1)‖
  · left
    obtain ⟨hsh, _, ⟨m', hm', hprox⟩, hsc⟩ := hPa n hPn
    obtain ⟨h1, h2⟩ := hfl m' hm' K₁ hsh hprox hsc hge hK₁
    exact ⟨hge, h1, h2⟩
  · right
    exact lt_of_not_ge hge

/-- Planar zero-area criterion from `RescaleRetreatPrior.prior_coverage`:
absence of `Retreat.Wall c n (n - m) B A (φ A)` along frequent shielded proximity-drop scales
forces `Ample c` and hence has planar Lebesgue measure zero. -/
public theorem infiniteReturns_no_retreat_wall_null
    {m k : ℕ} {B δ : ℝ} {φ : ℝ → ℝ}
    (hk : 0 < k) (hB : 1 ≤ B) (hδ : 0 < δ)
    (hq : ∀ A, 1 ≤ A → 0 < φ A) (hu : ∀ A, 1 ≤ A → φ A ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ L : ℝ, 1 ≤ L → ∃ᶠ n : ℕ in atTop,
        Shielded c n B ∧
        (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) ∧
        ∀ A, 1 ≤ A → A ≤ L → ¬Span.Retreat.Wall c n (n - m) B A (φ A)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, Span.Retreat.prior_coverage hc.1 m hk hB hδ hq hu hc.2⟩

/-- Planar zero-area criterion from `RescaleRetreatCount.count_coverage`:
absence of `Retreat.Count c n (n - m) (N A) B A` along frequent shielded proximity-drop scales
forces `Ample c` and hence has planar Lebesgue measure zero. -/
public theorem infiniteReturns_no_retreat_count_null
    {m k : ℕ} {B δ : ℝ} {N : ℝ → ℕ}
    (hk : 0 < k) (hB : 1 ≤ B) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ L : ℝ, 1 ≤ L → ∃ᶠ n : ℕ in atTop,
        Shielded c n B ∧
        (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) ∧
        ∀ A, 1 ≤ A → A ≤ L → ¬Span.Retreat.Count c n (n - m) (N A) B A} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, Span.Retreat.count_coverage hc.1 m hk hB hδ N hc.2⟩

end

end MandelbrotArea.Periods
