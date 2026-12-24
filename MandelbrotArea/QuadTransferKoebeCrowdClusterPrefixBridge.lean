module

public import MandelbrotArea.QuadTransferKoebeHiddenCancelledPinchBridge
public import MandelbrotArea.SurgeryCrowdCoverage
public import MandelbrotArea.SurgeryPrefixPackingCoverage
public import MandelbrotArea.SurgeryBarrierCoverage
public import MandelbrotArea.ClusterCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 146: Universal `¬Ample` Cluster-Count & Crowd-Window Blowup Across All 5 Cells, Cell 1 `StrictInterior` `PrefixPacking` Obstruction, and `Periods.hidden` Barrier-Root Outer Exclusion & Superpolynomial `Cluster.mass` Blowup

Building directly on Pass 145 (`QuadTransferKoebeHiddenCancelledPinchBridge.lean`):

1. **Original Theorem 1 (`not_ample_low_nearest_cluster_count_and_crowd_window_blowup`):**
   Universal non-vacuous crowding & barrier obstruction holding on ALL 5 open cells
   (`c ∉ attracting ∧ ¬Ample c`): for every `1 ≤ C` and `m : ℕ`:
   - `∀ᶠ n in atTop, Visits.Low c C n → ∀ H, Cluster.Nearest c n H → m * (n / period H) < Cluster.count c C n H`
     (unbounded relative cluster mass `count / (n / period H) → ∞` via `Cluster.Nearest.bound` + `Cluster.nearest_coverage`);
   - `∀ᶠ n in atTop, Visits.Low c C n → ∀ H, Surgery.Crowd.Selected c n H → m < (Surgery.Crowd.window c C n H).card`
     (via `Surgery.Crowd.obstruction`);
   - `∀ {t B : ℝ}, 0 < t → 0 < B → ∀ᶠ n in atTop, ‖dyn c n‖ < B → t * Real.log (B / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B`
     (unconditional arbitrary-`t` super-logarithmic barrier growth via `Surgery.Barrier.obstruction`, requiring neither `Low` nor Half B).

2. **Original Theorem 2 (`strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock`):**
   On Cell 1 (`StrictInteriorMacroscopicWindowPeer c` with `c ∉ attracting ∧ ¬Ample c`):
   fuses `Contacts.gain ≥ ε` at strict-interior macroscopic window scales with
   `Surgery.PrefixPacking.obstruction` to prove that for every `1 ≤ B` and `1 ≤ A`,
   at infinitely many macroscopic windows `k` (and eventually at all strict-interior scales),
   `ε ≤ Contacts.gain c (period (U k) - 1)` AND every `Surgery.PrefixPacking.Protected c i j B`
   split `i + 1 + j = period (U k) - 1` satisfies
   `∃ l ≤ j, A * ‖dyn c (i + 1)‖ * ‖dyn c l‖ < ‖dyn c (period (U k) - 1)‖`.

3. **Original Theorem 3 (`hidden_barrier_roots_outer_exclusion_and_superpoly_mass_lock`):**
   On Cells 4 & 5 (`Periods.hidden ∩ InfiniteReturns`):
   - Every `V ∈ Surgery.Barrier.roots c n B` satisfies `period V ≤ n`,
     `(central V).val ∈ Sublevel.piece c n B`, `Metric.infDist c Mᶜ ≤ dist c (central V).val`, and
     `Disjoint (ball (central V).val (1 / (4 * jac V))) (ball c (Metric.infDist c Mᶜ))`.
   - For every `1 ≤ C`, `1 ≤ B`, and `m : ℕ`, eventually along `Visits.Low c C (n + 1)`,
     superpolynomial drop `(12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B`
     forces `m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)` (with all contributing
     roots outside `ball c R₀` while `Sublevel.piece c (n + 1) B` crosses every `sphere c r`, `0 < r < R₀`).

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_crowd_cluster_prefix_cells`):**
   Upgrades Pass 145's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   with the universal `Cluster.count` / `Crowd.window` / `Barrier.obstruction` locks on Cells 1–3
   and `Barrier.roots` outer exclusion + superpolynomial `Cluster.mass` blowup on Cells 4–5.
-/

namespace MandelbrotArea.QuadTransferKoebeCrowdClusterPrefixBridge

noncomputable section

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge
open MandelbrotArea.QuadTransferKoebeDensityNullBridge
open MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
open MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
open MandelbrotArea.QuadTransferKoebeGainMarginBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge
open MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge
open MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenDynPrefixPigeonholeBridge
open MandelbrotArea.QuadTransferKoebeHiddenCancelledPinchBridge

/-- **Original Theorem 1 (All 5 Cells — Universal `¬Ample` Relative Cluster-Count Blowup,
Crowd-Window Blowup, and Unconditional Arbitrary-`t` Super-Logarithmic Barrier Growth):** -/
public theorem not_ample_low_nearest_cluster_count_and_crowd_window_blowup
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c) :
    (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ,
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
        ∀ H : ↑components, Cluster.Nearest c n H →
          m * (n / period H) < Cluster.count c C n H) ∧
    (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ,
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
        ∀ H : ↑components, Surgery.Crowd.Selected c n H →
          m < (Surgery.Crowd.window c C n H).card) ∧
    (∀ {t B : ℝ}, 0 < t → 0 < B →
      ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ < B →
        t * Real.log (B / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B) := by
  refine ⟨fun {C} hC m => ?_,
    fun {C} hC m => Surgery.Crowd.obstruction hna hC hnotA m,
    fun {t B} ht hB => Surgery.Barrier.obstruction hna hnotA ht hB⟩
  by_contra hnot_ev
  have hfreq : ∃ᶠ n : ℕ in atTop,
      Visits.Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
        Cluster.count c C n H ≤ m * (n / period H) := by
    rw [Filter.not_eventually] at hnot_ev
    refine hnot_ev.mono fun n hn => ?_
    push Not at hn
    exact hn
  have hBpos : 0 < C * (2 * Real.exp 1 ^ 2) ^ m := by
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hbase : 0 < 2 * Real.exp 1 ^ 2 := by positivity
    positivity
  have hfreq_score : ∃ᶠ n : ℕ in atTop,
      ∃ H : ↑components, Cluster.Nearest c n H ∧
        dist c (central H).val * jac H ≤ C * (2 * Real.exp 1 ^ 2) ^ m := by
    refine hfreq.mono fun n ⟨hlow, H, hnear, hcnt⟩ => ?_
    exact ⟨H, hnear, hnear.bound hC hna hlow hcnt⟩
  exact hnotA (Cluster.nearest_coverage hna hBpos hfreq_score)

/-- **Original Theorem 2 (Cell 1 — `StrictInteriorMacroscopicWindowPeer` Positive-Gain
`Surgery.PrefixPacking.obstruction` & Arbitrary-`t` `Surgery.Barrier.obstruction` Lock):** -/
public theorem strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop,
        0 < r k ∧ 2 ≤ period (U k) ∧
        dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
        ε ≤ Contacts.gain c (period (U k) - 1)) ∧
      (∀ {B A : ℝ}, 1 ≤ B → 1 ≤ A →
        ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ε ≤ Contacts.gain c (period (U k) - 1) ∧
            ∀ i j : ℕ, i + 1 + j = period (U k) - 1 →
              Surgery.PrefixPacking.Protected c i j B →
                ∃ l ≤ j, A * ‖dyn c (i + 1)‖ * ‖dyn c l‖ < ‖dyn c (period (U k) - 1)‖) := by
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  have hper2 : ∀ᶠ k in atTop, 2 ≤ period (U k) := hper.eventually (eventually_ge_atTop 2)
  have hgain_of : ∀ k : ℕ, Punctures.Shape.Window (U k) (r k) → 2 ≤ period (U k) →
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      ε ≤ Contacts.gain c (period (U k) - 1) := by
    intro k hwk hp2 hrk hdist_le
    have hdist_lt : dist c (central (U k)).val < 4 * r k := by
      have h1 : 4 / (1 + ε) < 4 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      calc dist c (central (U k)).val
          ≤ (4 / (1 + ε)) * r k := hdist_le
        _ < 4 * r k := mul_lt_mul_of_pos_right h1 hrk
    set m : ℕ := period (U k) - 1
    have hm1 : 1 ≤ m := by omega
    have hcl : Schottky.clear c (4 * r k) m := by
      intro t ht i hi
      have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
        rw [Metric.mem_ball] at ht ⊢
        have htri := dist_triangle t c (central (U k)).val
        linarith
      exact hwk.free t ht_in i hi
    have hprox_prev : 4 * r k ≤ Contacts.proximity c (m - 1) := by
      by_contra hlt
      push Not at hlt
      have hspec := (Contacts.closest_spec c (m - 1)).1
      have hG_per : period (Contacts.closest c (m - 1)) ≤ m := by omega
      have hG_in : (central (Contacts.closest c (m - 1))).val ∈ ball c (4 * r k) := by
        rw [Metric.mem_ball, dist_comm]; exact hlt
      have hG_pos : 0 < period (Contacts.closest c (m - 1)) := period_pos _
      exact hcl (central (Contacts.closest c (m - 1))).val hG_in
        (period (Contacts.closest c (m - 1)) - 1) (by omega) (central_hit _).hit
    have hprox_cur : Contacts.proximity c m ≤ dist c (central (U k)).val :=
      (Contacts.closest_spec c m).2 (U k) (by omega)
    have hprox_pos : 0 < Contacts.proximity c m := Contacts.proximity_pos hna m
    have h4_div : 1 + ε ≤ 4 * r k / dist c (central (U k)).val := by
      have hd_pos : 0 < dist c (central (U k)).val := center_dist_pos hna (U k)
      rw [le_div_iff₀ hd_pos]
      have hmul := mul_le_mul_of_nonneg_left hdist_le (show (0 : ℝ) ≤ 1 + ε by positivity)
      have hEq : (1 + ε) * ((4 / (1 + ε)) * r k) = 4 * r k := by
        field_simp [show (1 + ε : ℝ) ≠ 0 by positivity]
      linarith
    have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c m := by
      rw [Contacts.gain]
      have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c m :=
        div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
      have hdiv2 : 4 * r k / Contacts.proximity c m ≤
          Contacts.proximity c (m - 1) / Contacts.proximity c m :=
        div_le_div_of_nonneg_right hprox_prev hprox_pos.le
      linarith
    linarith
  have hfreq_gain : ∃ᶠ k in atTop,
      0 < r k ∧ 2 ≤ period (U k) ∧
      dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
      ε ≤ Contacts.gain c (period (U k) - 1) := by
    refine ((hfreq.and_eventually hwin).and_eventually hper2).mono ?_
    rintro k ⟨⟨⟨hrk, hdist⟩, hwk⟩, hp2⟩
    exact ⟨hrk, hp2, hdist, hgain_of k hwk hp2 hrk hdist⟩
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hper) (M + 1)
    exact ⟨K, fun k hk => by have := hK k hk; omega⟩
  refine ⟨ε, U, r, hε, hwin, hr0, hper, hfreq_gain, fun {B A} hB hA => ?_⟩
  have hobs := hper_sub.eventually (Surgery.PrefixPacking.obstruction hna hnotA hε hB hA)
  filter_upwards [hwin, hper2, hobs] with k hwk hp2 hok hrk hdist
  have hgk := hgain_of k hwk hp2 hrk hdist
  exact ⟨hgk, hok hgk⟩

/-- **Original Theorem 3 (Cells 4 & 5 — `Periods.hidden` Barrier-Root Maximal-Disk Exclusion,
Unbounded Superpolynomial `Cluster.mass` Blowup, and Sphere-Crossing Lock):** -/
public theorem hidden_barrier_roots_outer_exclusion_and_superpoly_mass_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) (hinf : Renorm.InfiniteReturns c) :
    (∀ (n : ℕ) {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c n B →
      period V ≤ n ∧
      (central V).val ∈ Sublevel.piece c n B ∧
      Metric.infDist c Mᶜ ≤ dist c (central V).val ∧
      Disjoint (ball (central V).val (1 / (4 * jac V))) (ball c (Metric.infDist c Mᶜ))) ∧
    (∀ {C B : ℝ} (m : ℕ), 1 ≤ C → 1 ≤ B →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
        (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B →
        m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) ∧
        (∀ V ∈ Surgery.Barrier.roots c (n + 1) B, Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
        (∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
          ∃ w ∈ sphere c r, w ∈ Sublevel.piece c (n + 1) B ∧ ‖dyn w (n + 1)‖ < B)) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hna_zd := hidden_pointwise_not_ample_and_zero_attracting_density hh
  have hnotA : ¬Ample c := hna_zd.1
  have hroots : ∀ (n : ℕ) {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c n B →
      period V ≤ n ∧
      (central V).val ∈ Sublevel.piece c n B ∧
      Metric.infDist c Mᶜ ≤ dist c (central V).val ∧
      Disjoint (ball (central V).val (1 / (4 * jac V))) (ball c (Metric.infDist c Mᶜ)) := by
    intro n B V hV
    obtain ⟨hper, hmem⟩ := Surgery.Barrier.mem_roots.mp hV
    exact ⟨hper, hmem, hmax.2.2.2 V, hna_zd.2.2.2 V⟩
  refine ⟨hroots, fun {C B} m hC hB => ?_⟩
  filter_upwards [low_superpoly_dyn_forces_barrier_roots_mass_gt_of_not_ample
      hinf.exceptional_mem.2 hnotA hC hB (m := m)] with n hmass hlow hsuper
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hscale_ge1 : (1 : ℝ) ≤ (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 2) := by
      rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : (1 : ℝ) ≤ 4 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have hbase : (1 : ℝ) ≤ 12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2) := by nlinarith
    exact one_le_pow₀ hbase
  have hdyn_lt : ‖dyn c (n + 1)‖ < B := by
    calc ‖dyn c (n + 1)‖
        = 1 * ‖dyn c (n + 1)‖ := (one_mul _).symm
      _ ≤ (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ :=
          mul_le_mul_of_nonneg_right hscale_ge1 (norm_nonneg _)
      _ < B := hsuper
  refine ⟨hmass hlow hsuper, fun V hV => (hroots (n + 1) V hV).2.2.1, fun r hr => ?_⟩
  exact (hidden_sublevel_piece_sphere_crossing_and_halfB_logarithmic_core hh).1 (Nat.succ_pos n) hdyn_lt r hr

/-- **Original Theorem 4 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):**
Upgrades Pass 145's exact 5-cell equivalence by equipping:
- Cell 1 with arbitrary-`t` `Surgery.Barrier.obstruction` and relative `Cluster.count` blowup;
- Cell 3 with universal `Cluster.count` & `Surgery.Crowd.window` blowup;
- Cells 4 & 5 with `Surgery.Barrier.roots` maximal-disk exclusion & superpolynomial `Cluster.mass` blowup. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_crowd_cluster_prefix_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {t B : ℝ}, 0 < t → 0 < B → ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ < B →
          t * Real.log (B / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B) ∧
        (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            m * (n / period H) < Cluster.count c C n H)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
          Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
          (∀ᶠ k in atTop, 16 * (r k * jac (U k)) ^ 2 ≤ score c (U k)) ∧
          Tendsto (fun k => score c (U k)) atTop atTop) ∧
        ((∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
          ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
            let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
            (∀ n, 1 ≤ m n) ∧
            (∀ n (i : Fin (m n)),
              r n / 4 < dist c (central (V n i.castSucc)).val ∧
              dist c (central (V n i.castSucc)).val < 3 * r n ∧
              1 / (12 * r n) ≤ jac (V n i.castSucc)) ∧
            (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc))) ∧
        (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            m * (n / period H) < Cluster.count c C n H) ∧
        (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Surgery.Crowd.Selected c n H →
            m < (Surgery.Crowd.window c C n H).card)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)) ∧
        (∀ (n : ℕ) {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c n B →
          Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
        (∀ {C B : ℝ} (m : ℕ), 1 ≤ C → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B →
            m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)) ∧
        (∀ (n : ℕ) {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c n B →
          Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
        (∀ {C B : ℝ} (m : ℕ), 1 ≤ C → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B →
            m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_cancelled_pinch_cells]
  have hcell1_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {t B : ℝ}, 0 < t → 0 < B → ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ < B →
          t * Real.log (B / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B) ∧
        (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            m * (n / period H) < Cluster.count c C n H)} := by
    ext c
    constructor
    · rintro ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8⟩
      obtain ⟨hcl, _, hbar⟩ :=
        not_ample_low_nearest_cluster_count_and_crowd_window_blowup hinf.exceptional_mem.2 hnotA
      exact ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8, hbar, hcl⟩
    · rintro ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8, _, _⟩
      exact ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8⟩
  have hcell3_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
          ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
            let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
            (∀ n, 1 ≤ m n) ∧
            (∀ n (i : Fin (m n)),
              r n / 4 < dist c (central (V n i.castSucc)).val ∧
              dist c (central (V n i.castSucc)).val < 3 * r n ∧
              1 / (12 * r n) ≤ jac (V n i.castSucc)) ∧
            (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)))} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
          ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
            let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
            (∀ n, 1 ≤ m n) ∧
            (∀ n (i : Fin (m n)),
              r n / 4 < dist c (central (V n i.castSucc)).val ∧
              dist c (central (V n i.castSucc)).val < 3 * r n ∧
              1 / (12 * r n) ≤ jac (V n i.castSucc)) ∧
            (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc))) ∧
        (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            m * (n / period H) < Cluster.count c C n H) ∧
        (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Surgery.Crowd.Selected c n H →
            m < (Surgery.Crowd.window c C n H).card)} := by
    ext c
    constructor
    · rintro ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8⟩
      obtain ⟨hcl, hcr, _⟩ :=
        not_ample_low_nearest_cluster_count_and_crowd_window_blowup hinf.exceptional_mem.2 hnotA
      exact ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8, hcl, hcr⟩
    · rintro ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8, _, _⟩
      exact ⟨hinf, h1, h2, h3, h4, h5, h6, h7, hnotA, h8⟩
  have hcell4_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)) ∧
        (∀ (n : ℕ) {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c n B →
          Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
        (∀ {C B : ℝ} (m : ℕ), 1 ≤ C → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B →
            m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
      obtain ⟨hro, hsp⟩ := hidden_barrier_roots_outer_exclusion_and_superpoly_mass_lock hh hinf
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
        fun n {B} V hV => (hro n V hV).2.2.1,
        fun {C B} m hC hB => (hsp m hC hB).mono fun n hn hlow hs => (hn hlow hs).1⟩
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, _, _⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  have hcell5_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)) ∧
        (∀ (n : ℕ) {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c n B →
          Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
        (∀ {C B : ℝ} (m : ℕ), 1 ≤ C → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B →
            m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
      obtain ⟨hro, hsp⟩ := hidden_barrier_roots_outer_exclusion_and_superpoly_mass_lock hh hinf
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
        fun n {B} V hV => (hro n V hV).2.2.1,
        fun {C B} m hC hB => (hsp m hC hB).mono fun n hn hlow hs => (hn hlow hs).1⟩
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, _, _⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  rw [hcell1_eq, hcell3_eq, hcell4_eq, hcell5_eq]

end
