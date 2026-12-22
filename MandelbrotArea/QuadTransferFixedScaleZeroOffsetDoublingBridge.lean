module

public import MandelbrotArea.QuadTransferClearDiskCardioidRadialBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 125: Fixed-Scale Zero-Offset Upgrade of `ClearDiskDoublingTwin` & Elimination of Pass 122's Quantifier Gap

Pass 125 closes Pass 122's 3-way quantifier gap on `ClearDiskDoublingTwin` unconditionally:

1. `clearDiskDoublingTwin_implies_fixedScale_or_dropTwin`:
   On `InfiniteReturns c ∧ ¬Ample c`, EVERY `ClearDiskDoublingTwin c` satisfies
   `FixedScaleDoublingTwin c ∨ DropTwin c`.
   - If NO fixed `(N₀, ε₀)` clears `ball (central H_k) (ε₀ * dist(c, H_k))` up to
     `period H_k - 1 - N₀` infinitely often, then `LocalSize.hit + Ramified.avoid + infinite_scores`
     upgrades the shorter critical hits directly into `DropTwin c`.
   - Otherwise, extracting the infinitely-often subsequence produces a `FixedScaleDoublingTwin c`
     witness with FIXED `ε₀ > 0` and FIXED `N₀ : ℕ`.
2. `nonAmple_persistentPairs_fixedScaleDoubling_or_dropTwin`:
   Sharpens Pass 120's dichotomy unconditionally: on `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c`,
   `FixedScaleDoublingTwin c ∨ DropTwin c` holds.
3. `fixedScaleDoublingTwin_zero_offset_window_and_cardioid_radial_lock`:
   COMPLETELY ELIMINATES BOTH FAILURE BRANCHES OF PASS 122's QUANTIFIER GAP on `FixedScaleDoublingTwin c`:
   every `FixedScaleDoublingTwin c` with `InfiniteReturns c` unconditionally admits diverging-scale
   `Punctures.Shape.Window (H k) (r k)` (`r k * jac (H k) → ∞`), exact `3*π/2` cardioid area limit,
   `score * vol / dist² → 3*π/2`, `vol / dist² → 0`, uniform `localAtom` convergence, `radialTotal` sum,
   AND zero-offset + same-period component exclusion: eventually for EVERY component `U ≠ H k` with
   `period U ≤ period (H k)`, `8 * r k ≤ dist (central U) (central (H k))`.
4. `fixedScaleDoublingTwin_marked_based_and_twin_distance_lock`:
   Every `FixedScaleDoublingTwin c` with `InfiniteReturns c` admits a fixed `δ₀ > 0` with eventual
   `Marked.Based (central H_k) (δ₀ * dist(c, H_k)) (period H_k - 1) f`, diverging scale
   `(δ₀ * dist(c, H_k)) * jac(H_k) → ∞`, `period (G k) = 2 * period (H k)`,
   `dist(G_k, H_k) / dist(c, H_k) → 0`, and `dist(c, H_k) → infDist c Mᶜ`, `dist(c, G_k) → infDist c Mᶜ`.
5. `infiniteReturns_null_iff_fixedScaleDoubling_and_dropTwin_null`:
   Sharpens the exact 4-way measure decomposition of `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   unconditionally to `{remainingBoundary, Periods.hidden} × {FixedScaleDoublingTwin, DropTwin}`.
-/

namespace MandelbrotArea.QuadTransferFixedScaleZeroOffsetDoublingBridge

noncomputable section

open scoped Topology Real
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull
open MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
open MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
open MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge
open MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge
open MandelbrotArea.QuadTransferClearDiskCardioidRadialBridge

/-- Fixed-scale period-doubling twin sub-regime:
uniform `Slow (A, B)` witness sequence with `period (G_k) = 2 * period (H_k)`,
`2 * period (H_k) + k < n_k`, and a FIXED-SCALE comparison disk
`clear (central H_k) (ε₀ * dist(c, H_k)) (period H_k - 1 - N₀)` with fixed `ε₀ > 0` and `N₀ : ℕ`. -/
@[expose] public def FixedScaleDoublingTwin (c : ℂ) : Prop :=
  ∃ (A B ε₀ : ℝ) (N₀ : ℕ), 0 < A ∧ 1 ≤ B ∧ 0 < ε₀ ∧
    ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H G : ℕ → ↑components),
      ∀ k : ℕ,
        k < n k ∧
        ‖z k‖ < ((k : ℝ) + 1)⁻¹ ∧
        Slow c (z k) (n k) A B ∧
        Both c (z k) (n k) k (((k : ℝ) + 1)⁻¹) ∧
        Stops c (z k) (n k) (H k) ∧
        k < period (H k) ∧
        (k : ℝ) < score c (H k) ∧
        k < period (G k) ∧
        (k : ℝ) < score c (G k) ∧
        period (G k) = 2 * period (H k) ∧
        2 * period (H k) + k < n k ∧
        dist (central (G k)).val (central (H k)).val <
          ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val ∧
        clear (central (H k)).val (ε₀ * dist c (central (H k)).val) (period (H k) - 1 - N₀)

private lemma both_mono_fs {c z : ℂ} {n N₁ N₂ : ℕ} {ε₁ ε₂ : ℝ}
    (hN : N₁ ≤ N₂) (hε : ε₁ ≤ ε₂) (hboth : Both c z n N₂ ε₁) :
    Both c z n N₁ ε₂ := by
  obtain ⟨hN2n, ⟨H, hstop, hN2H, hscH, G, hN2G, hscG, hbr, hdist⟩, hrad⟩ := hboth
  have hN12 : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  refine ⟨lt_of_le_of_lt hN hN2n, ?_, fun j hj => ?_⟩
  · refine ⟨H, hstop, lt_of_le_of_lt hN hN2H, lt_of_le_of_lt hN12 hscH,
      G, lt_of_le_of_lt hN hN2G, lt_of_le_of_lt hN12 hscG, ?_, ?_⟩
    · rcases hbr with hdrop | ⟨hdbl, hlen⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hdbl, by omega⟩
    · exact lt_of_lt_of_le hdist (mul_le_mul_of_nonneg_right hε dist_nonneg)
  · obtain ⟨hlo, hhi⟩ := hrad j (le_trans hj hN)
    have hreach_nn : 0 ≤ reach c z n := by
      have : 0 ≤ dist c (central H).val := dist_nonneg
      rwa [hstop.dist_eq] at this
    exact ⟨hlo, le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hreach_nn)⟩

private lemma inv_succ_anti_fs {k m : ℕ} (h : k ≤ m) :
    ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact inv_anti₀ hk hkm

/-- Original Theorem 1 (Fixed-scale upgrade of `ClearDiskDoublingTwin`):
On `InfiniteReturns c ∧ ¬Ample c`, every `ClearDiskDoublingTwin c` satisfies
`FixedScaleDoublingTwin c ∨ DropTwin c`. -/
public theorem clearDiskDoublingTwin_implies_fixedScale_or_dropTwin
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hcl : ClearDiskDoublingTwin c) :
    FixedScaleDoublingTwin c ∨ DropTwin c := by
  obtain ⟨A, B, hA, hB, n, z, H, G, m, hspec⟩ := hcl
  by_cases hfix : ∃ (N₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∃ᶠ j in atTop, clear (central (H j)).val (ε₀ * dist c (central (H j)).val)
        (period (H j) - 1 - N₀)
  · left
    obtain ⟨N₀, ε₀, hε₀, hfreq⟩ := hfix
    have hex : ∀ k : ℕ, ∃ j, k ≤ j ∧
        clear (central (H j)).val (ε₀ * dist c (central (H j)).val) (period (H j) - 1 - N₀) :=
      fun k => frequently_atTop.mp hfreq k
    choose φ hφ using hex
    refine ⟨A, B, ε₀, N₀, hA, hB, hε₀, n ∘ φ, z ∘ φ, H ∘ φ, G ∘ φ, fun k => ?_⟩
    have hs := hspec (φ k)
    have hge := (hφ k).1
    have hinv := inv_succ_anti_fs hge
    have hcast : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hge
    exact ⟨lt_of_le_of_lt hge hs.2.1,
      lt_of_lt_of_le hs.2.2.1 hinv,
      hs.2.2.2.1,
      both_mono_fs hge hinv hs.2.2.2.2.1,
      hs.2.2.2.2.2.1,
      lt_of_le_of_lt hge hs.2.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hge hs.2.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1,
      lt_of_le_of_lt (Nat.add_le_add_left hge _) hs.2.2.2.2.2.2.2.2.2.2.2.1,
      lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_right hinv dist_nonneg),
      (hφ k).2⟩
  · right
    push Not at hfix
    have hdrop_k : ∀ k : ℕ, ∃ (nk : ℕ) (zk : ℂ) (Hk Gk : ↑components),
        k < nk ∧ ‖zk‖ < ((k : ℝ) + 1)⁻¹ ∧ Slow c zk nk A B ∧
        Both c zk nk k (((k : ℝ) + 1)⁻¹) ∧ Stops c zk nk Hk ∧
        k < period Hk ∧ (k : ℝ) < score c Hk ∧
        k < period Gk ∧ (k : ℝ) < score c Gk ∧
        period Gk + k < period Hk ∧
        dist (central Gk).val (central Hk).val < ((k : ℝ) + 1)⁻¹ * dist c (central Hk).val := by
      intro k
      have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfin_sc : {U : ↑components | score c U ≤ (k : ℝ) + 1}.Finite :=
        not_infinite.mp fun hi => hna (infinite_scores hposk hi)
      have hfin : ({U : ↑components | period U ≤ k} ∪
          {U : ↑components | score c U ≤ (k : ℝ) + 1}).Finite :=
        (Ramified.finite k).union hfin_sc
      obtain ⟨δ, hδ_pos, havoid⟩ := Ramified.avoid hinf hfin
      let ε₀ : ℝ := min (((k : ℝ) + 1)⁻¹) (δ / 2)
      have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (half_pos hδ_pos)
      have hev : ∀ᶠ j in atTop, ¬ clear (central (H j)).val (ε₀ * dist c (central (H j)).val)
          (period (H j) - 1 - k) := hfix k ε₀ hε₀_pos
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hev
      obtain ⟨j₁, hj₁⟩ := exists_nat_gt (δ⁻¹)
      set j := max (max k j₀) j₁
      have hkj : k ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
      have hj0j : j₀ ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
      have hj1j : j₁ ≤ j := le_max_right _ _
      have hj_inv_lt_δ : ((j : ℝ) + 1)⁻¹ < δ := by
        have h1 : δ⁻¹ < (j : ℝ) + 1 := by
          have : (j₁ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj1j
          linarith
        exact (inv_lt_comm₀ (by positivity) hδ_pos).mpr h1
      have hs := hspec j
      have hinv := inv_succ_anti_fs hkj
      have hcast : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
      have hnot_cl := hj₀ j hj0j
      unfold clear at hnot_cl
      push Not at hnot_cl
      obtain ⟨w, hw_ball, i, hi_lt, hcrit⟩ := hnot_cl
      obtain ⟨G', hG'_val, hG'_dvd⟩ := LocalSize.hit hcrit
      have hG'_per_le : period G' ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hG'_dvd
      have hG'_drop : period G' + k < period (H j) := by omega
      have hdist_ε₀ : dist (central G').val (central (H j)).val <
          ε₀ * dist c (central (H j)).val := by
        rw [hG'_val]
        exact Metric.mem_ball.mp hw_ball
      have hpos_distH : 0 < dist c (central (H j)).val := by
        rw [hs.2.2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt hs.2.1) hs.2.2.2.1.1
      have hε₀_lt_δ : ε₀ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      have hdist_δ : dist (central G').val (central (H j)).val <
          δ * dist c (central (H j)).val :=
        lt_trans hdist_ε₀ (mul_lt_mul_of_pos_right hε₀_lt_δ hpos_distH)
      have hz_δ : ‖z j‖ < δ := lt_trans hs.2.2.1 hj_inv_lt_δ
      have hnotT := havoid hs.2.2.2.1.1 hz_δ hs.2.2.2.2.2.1 G' hdist_δ
      have hk_perG' : k < period G' := lt_of_not_ge fun hle => hnotT (Or.inl hle)
      have hk_scG' : (k : ℝ) < score c G' := by
        have hgt : (k : ℝ) + 1 < score c G' := lt_of_not_ge fun hle => hnotT (Or.inr hle)
        linarith
      have hdist_k : dist (central G').val (central (H j)).val <
          ((k : ℝ) + 1)⁻¹ * dist c (central (H j)).val :=
        lt_of_lt_of_le hdist_ε₀ (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
      exact ⟨n j, z j, H j, G',
        lt_of_le_of_lt hkj hs.2.1,
        lt_of_lt_of_le hs.2.2.1 hinv,
        hs.2.2.2.1,
        both_mono_fs hkj hinv hs.2.2.2.2.1,
        hs.2.2.2.2.2.1,
        lt_of_le_of_lt hkj hs.2.2.2.2.2.2.1,
        lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.1,
        hk_perG',
        hk_scG',
        hG'_drop,
        hdist_k⟩
    choose n' z' H' G' hdrop_spec using hdrop_k
    exact ⟨A, B, hA, hB, n', z', H', G', hdrop_spec⟩

/-- Original Theorem 2 (Sharpened sub-regime dichotomy on `InfiniteReturns ∧ ¬Ample`):
Every `c` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c` satisfies
`FixedScaleDoublingTwin c ∨ DropTwin c`. -/
public theorem nonAmple_persistentPairs_fixedScaleDoubling_or_dropTwin
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hpp : FullPull.PersistentPairs c) :
    FixedScaleDoublingTwin c ∨ DropTwin c := by
  rcases nonAmple_persistentPairs_clearDiskDoubling_or_dropTwin hinf hna hpp with hcl | hdrop
  · exact clearDiskDoublingTwin_implies_fixedScale_or_dropTwin hinf hna hcl
  · exact Or.inr hdrop

/-- Original Theorem 3 (Complete elimination of Pass 122's quantifier gap on `FixedScaleDoublingTwin`):
For every `FixedScaleDoublingTwin c` with `InfiniteReturns c`, there exist witness sequences
`(H, G : ℕ → ↑components)` and window radii `r : ℕ → ℝ` such that unconditionally:
- `∀ᶠ k in atTop, Punctures.Shape.Window (H k) (r k)` (hence zero-offset clearance
  `clear (central H_k) (8 * r k) (period H_k - 1)` AND same-period root uniqueness),
- `Tendsto (fun k => r k * jac (H k)) atTop atTop`,
- `Tendsto (fun k => jac (H k) ^ 2 * volume.real (H k).val) atTop (𝓝 (3 * π / 2))`,
- `Tendsto (fun k => score c (H k) * volume.real (H k).val / dist c (central (H k)).val ^ 2) atTop (𝓝 (3 * π / 2))`,
- `Tendsto (fun k => volume.real (H k).val / dist c (central (H k)).val ^ 2) atTop (𝓝 0)`,
- `TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1}`,
- `HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ)) Shape.radialTotal`,
- and eventually for EVERY hyperbolic component `U ≠ H k` with `period U ≤ period (H k)`,
  `8 * r k ≤ dist (central U).val (central (H k)).val`. -/
public theorem fixedScaleDoublingTwin_zero_offset_window_and_cardioid_radial_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hfs : FixedScaleDoublingTwin c) :
    ∃ (H G : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ k, period (G k) = 2 * period (H k)) ∧
      (∀ᶠ k in atTop, Punctures.Shape.Window (H k) (r k)) ∧
      Tendsto (fun k => r k * jac (H k)) atTop atTop ∧
      Tendsto (fun k => jac (H k) ^ 2 * volume.real (H k).val) atTop (𝓝 (3 * π / 2)) ∧
      Tendsto (fun k => score c (H k) * volume.real (H k).val /
        dist c (central (H k)).val ^ 2) atTop (𝓝 (3 * π / 2)) ∧
      Tendsto (fun k => volume.real (H k).val / dist c (central (H k)).val ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun k => Shape.localAtom (H k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1} ∧
      HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (H k) j) : ℝ) : ℂ))
        Shape.radialTotal ∧
      (∀ᶠ k in atTop, ∀ U : ↑components, period U ≤ period (H k) →
        (central U).val ≠ (central (H k)).val →
        8 * r k ≤ dist (central U).val (central (H k)).val) := by
  obtain ⟨_, _, ε₀, N₀, _, _, hε₀, n, z, H, G, hspec⟩ := hfs
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv)
  have hzero : ∀ k, (quad c)^[n k] (z k) = 0 := fun k => (hspec k).2.2.1.1
  have hstop : ∀ k, Stops c (z k) (n k) (H k) := fun k => (hspec k).2.2.2.2.1
  have hsc : Tendsto (fun k => score c (H k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
  have hcl : ∀ k, clear (central (H k)).val (ε₀ * dist c (central (H k)).val)
      (period (H k) - 1 - N₀) :=
    fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨r, hwin, hrjac⟩ :=
    clearDisk_fixed_scale_diverging_shape_window hinf hε₀ N₀ hz hzero hstop hsc hcl
  obtain ⟨harea1, harea2, harea3⟩ :=
    clearDisk_fixed_scale_cardioid_area_and_ratio hinf hε₀ N₀ hz hzero hstop hsc hcl
  obtain ⟨hatom, hrad⟩ :=
    clearDisk_fixed_scale_uniform_radial_atoms hinf hε₀ N₀ hz hzero hstop hsc hcl
  have hexcl : ∀ᶠ k in atTop, ∀ U : ↑components, period U ≤ period (H k) →
      (central U).val ≠ (central (H k)).val →
      8 * r k ≤ dist (central U).val (central (H k)).val := by
    filter_upwards [hwin] with k hwk U hle hne
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hcl0 : clear (central (H k)).val (8 * r k) (period (H k) - 1 - 0) := by
        simpa [Nat.sub_zero] using hwk.free
      exact Ramified.smaller_dist_offset hcl0 (by omega)
    · by_contra hdist_lt
      push Not at hdist_lt
      have hmem : (central U).val ∈ ball (central (H k)).val (8 * r k) :=
        Metric.mem_ball.mpr hdist_lt
      have hhit : critical (period (H k) - 1) (central U).val = 0 := by
        rw [← heq]
        exact (central_hit U).hit
      exact hne (hwk.only (central U).val hmem hhit)
  exact ⟨H, G, r, fun k => (hspec k).2.2.2.2.2.2.2.2.2.1,
    hwin, hrjac, harea1, harea2, harea3, hatom, hrad, hexcl⟩

/-- Original Theorem 4 (Fixed-scale `Marked.Based` & twin-distance lock on `FixedScaleDoublingTwin`):
For every `FixedScaleDoublingTwin c` with `InfiniteReturns c`, there exist a fixed `δ₀ > 0`
and witness sequences `(H, G : ℕ → ↑components)` with:
- eventually `∃ f, Marked.Based (central H_k) (δ₀ * dist(c, H_k)) (period H_k - 1) f`,
- `Tendsto (fun k => (δ₀ * dist c (central (H k)).val) * jac (H k)) atTop atTop`,
- `∀ k, period (G k) = 2 * period (H k)`,
- `Tendsto (fun k => dist (central (G k)).val (central (H k)).val / dist c (central (H k)).val) atTop (𝓝 0)`,
- `Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))`,
- `Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))`. -/
public theorem fixedScaleDoublingTwin_marked_based_and_twin_distance_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hfs : FixedScaleDoublingTwin c) :
    ∃ (δ₀ : ℝ) (H G : ℕ → ↑components),
      0 < δ₀ ∧
      (∀ᶠ k in atTop, ∃ f,
        Marked.Based (central (H k)).val (δ₀ * dist c (central (H k)).val) (period (H k) - 1) f) ∧
      Tendsto (fun k => (δ₀ * dist c (central (H k)).val) * jac (H k)) atTop atTop ∧
      (∀ k, period (G k) = 2 * period (H k)) ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
  obtain ⟨_, _, ε₀, N₀, _, _, hε₀, n, z, H, G, hspec⟩ := hfs
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) hinv)
  obtain ⟨δ₀, r₀, hδ₀, _, hr₀, hoff⟩ := Ramified.offset_extend hinf hε₀ N₀
  have hbased : ∀ᶠ k in atTop, ∃ f,
      Marked.Based (central (H k)).val (δ₀ * dist c (central (H k)).val) (period (H k) - 1) f := by
    filter_upwards [hz.eventually (Metric.ball_mem_nhds 0 hr₀)] with k hk
    have hzk : ‖z k‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hk
    exact hoff hzk (hspec k).2.2.1.1 (hspec k).2.2.2.2.1 (hspec k).2.2.2.2.2.2.2.2.2.2.2.2
  have hsc : Tendsto (fun k => score c (H k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun k => (δ₀ * dist c (central (H k)).val) * jac (H k)) atTop atTop := by
    have hdj : Tendsto (fun k => dist c (central (H k)).val * jac (H k)) atTop atTop := by
      rw [tendsto_atTop_atTop] at hsc ⊢
      intro b
      obtain ⟨M, hM⟩ := hsc ((max b 0) ^ 2)
      refine ⟨M, fun k hk => ?_⟩
      have hsq : (max b 0) ^ 2 ≤ (dist c (central (H k)).val * jac (H k)) ^ 2 := by
        simpa [score] using hM k hk
      have hnn : 0 ≤ dist c (central (H k)).val * jac (H k) :=
        mul_nonneg dist_nonneg (jac_pos (H k)).le
      have hle : max b 0 ≤ dist c (central (H k)).val * jac (H k) := by
        nlinarith [le_max_right b 0]
      exact (le_max_left b 0).trans hle
    exact (Filter.Tendsto.const_mul_atTop hδ₀ hdj).congr fun k => (mul_assoc δ₀ _ _).symm
  have hratio : Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_) hinv
    have hpos_d : 0 < dist c (central (H k)).val := by
      rw [(hspec k).2.2.2.2.1.dist_eq]
      exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
    exact (div_le_iff₀ hpos_d).mpr (hspec k).2.2.2.2.2.2.2.2.2.2.2.1.le
  have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
      (Eventually.of_forall fun k =>
        ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩) hz
    simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
  have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.1.dist_eq
    simpa [heq] using hreach
  have hdistGH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) atTop
        (𝓝 (0 * Metric.infDist c Mᶜ)) := hinv.mul hdistH
    rw [zero_mul] at hp
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.1.le) hp
  have hdistG : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1 := hdistH.sub hdistGH; rw [sub_zero] at h1
    have h2 := hdistH.add hdistGH; rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
    · have htr := dist_triangle c (central (G k)).val (central (H k)).val
      linarith
    · have htr := dist_triangle c (central (H k)).val (central (G k)).val
      rw [dist_comm (central (H k)).val (central (G k)).val] at htr
      linarith
  exact ⟨δ₀, H, G, hδ₀, hbased, hprod, fun k => (hspec k).2.2.2.2.2.2.2.2.2.1,
    hratio, hdistH, hdistG⟩

/-- Original Theorem 5 (Sharpened 4-way exact measure decomposition of `InfiniteReturns`):
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` is unconditionally equivalent to zero measure on
all four cells `{remainingBoundary, Periods.hidden} × {FixedScaleDoublingTwin, DropTwin}`. -/
public theorem infiniteReturns_null_iff_fixedScaleDoubling_and_dropTwin_null :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ FixedScaleDoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ FixedScaleDoublingTwin c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c} = 0 := by
  rw [infiniteReturns_null_iff_clearDiskDoubling_and_dropTwin_null]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hsub_b : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ FixedScaleDoublingTwin c} ⊆
        {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ ClearDiskDoublingTwin c} ∪
        {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c} := by
      intro c ⟨hinf, hrem, hfs⟩
      left
      refine ⟨hinf, hrem, ?_⟩
      obtain ⟨A, B, ε₀, N₀, hA, hB, hε₀, n, z, H, G, hspec⟩ := hfs
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (ε₀⁻¹)
      let shift : ℕ := max N₀ k₀
      refine ⟨A, B, hA, hB, fun k => n (k + shift), fun k => z (k + shift),
        fun k => H (k + shift), fun k => G (k + shift), fun k => k + shift, fun k => ?_⟩
      have hs := hspec (k + shift)
      have hge : k ≤ k + shift := Nat.le_add_right k shift
      have hinv := inv_succ_anti_fs hge
      have hcast : (k : ℝ) ≤ ((k + shift : ℕ) : ℝ) := Nat.cast_le.mpr hge
      have hN₀_le : N₀ ≤ k + shift := le_trans (le_max_left _ _) (Nat.le_add_left shift k)
      have hk₀_le : k₀ ≤ k + shift := le_trans (le_max_right _ _) (Nat.le_add_left shift k)
      have hinv_le_ε₀ : (((k + shift : ℕ) : ℝ) + 1)⁻¹ ≤ ε₀ := by
        have h1 : ε₀⁻¹ < ((k + shift : ℕ) : ℝ) + 1 := by
          have : (k₀ : ℝ) ≤ ((k + shift : ℕ) : ℝ) := Nat.cast_le.mpr hk₀_le
          linarith
        exact ((inv_lt_comm₀ (by positivity) hε₀).mpr h1).le
      have hcl_sh : clear (central (H (k + shift))).val
          ((((k + shift : ℕ) : ℝ) + 1)⁻¹ * dist c (central (H (k + shift))).val)
          (period (H (k + shift)) - 1 - (k + shift)) := by
        intro w hw i hi hcrit
        have hw' : w ∈ ball (central (H (k + shift))).val
            (ε₀ * dist c (central (H (k + shift))).val) :=
          ball_subset_ball (mul_le_mul_of_nonneg_right hinv_le_ε₀ dist_nonneg) hw
        exact hs.2.2.2.2.2.2.2.2.2.2.2.2 w hw' i (by omega) hcrit
      exact ⟨hge,
        lt_of_le_of_lt hge hs.1,
        lt_of_lt_of_le hs.2.1 hinv,
        hs.2.2.1,
        both_mono_fs hge hinv hs.2.2.2.1,
        hs.2.2.2.2.1,
        lt_of_le_of_lt hge hs.2.2.2.2.2.1,
        lt_of_le_of_lt hcast hs.2.2.2.2.2.2.1,
        lt_of_le_of_lt hge hs.2.2.2.2.2.2.2.1,
        lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.1,
        lt_of_le_of_lt (Nat.add_le_add_left hge _) hs.2.2.2.2.2.2.2.2.2.2.1,
        lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_right hinv dist_nonneg),
        hcl_sh⟩
    have hsub_h : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ FixedScaleDoublingTwin c} ⊆
        {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ ClearDiskDoublingTwin c} ∪
        {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c} := by
      intro c ⟨hinf, hh, hfs⟩
      left
      refine ⟨hinf, hh, ?_⟩
      obtain ⟨A, B, ε₀, N₀, hA, hB, hε₀, n, z, H, G, hspec⟩ := hfs
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (ε₀⁻¹)
      let shift : ℕ := max N₀ k₀
      refine ⟨A, B, hA, hB, fun k => n (k + shift), fun k => z (k + shift),
        fun k => H (k + shift), fun k => G (k + shift), fun k => k + shift, fun k => ?_⟩
      have hs := hspec (k + shift)
      have hge : k ≤ k + shift := Nat.le_add_right k shift
      have hinv := inv_succ_anti_fs hge
      have hcast : (k : ℝ) ≤ ((k + shift : ℕ) : ℝ) := Nat.cast_le.mpr hge
      have hN₀_le : N₀ ≤ k + shift := le_trans (le_max_left _ _) (Nat.le_add_left shift k)
      have hk₀_le : k₀ ≤ k + shift := le_trans (le_max_right _ _) (Nat.le_add_left shift k)
      have hinv_le_ε₀ : (((k + shift : ℕ) : ℝ) + 1)⁻¹ ≤ ε₀ := by
        have h1 : ε₀⁻¹ < ((k + shift : ℕ) : ℝ) + 1 := by
          have : (k₀ : ℝ) ≤ ((k + shift : ℕ) : ℝ) := Nat.cast_le.mpr hk₀_le
          linarith
        exact ((inv_lt_comm₀ (by positivity) hε₀).mpr h1).le
      have hcl_sh : clear (central (H (k + shift))).val
          ((((k + shift : ℕ) : ℝ) + 1)⁻¹ * dist c (central (H (k + shift))).val)
          (period (H (k + shift)) - 1 - (k + shift)) := by
        intro w hw i hi hcrit
        have hw' : w ∈ ball (central (H (k + shift))).val
            (ε₀ * dist c (central (H (k + shift))).val) :=
          ball_subset_ball (mul_le_mul_of_nonneg_right hinv_le_ε₀ dist_nonneg) hw
        exact hs.2.2.2.2.2.2.2.2.2.2.2.2 w hw' i (by omega) hcrit
      exact ⟨hge,
        lt_of_le_of_lt hge hs.1,
        lt_of_lt_of_le hs.2.1 hinv,
        hs.2.2.1,
        both_mono_fs hge hinv hs.2.2.2.1,
        hs.2.2.2.2.1,
        lt_of_le_of_lt hge hs.2.2.2.2.2.1,
        lt_of_le_of_lt hcast hs.2.2.2.2.2.2.1,
        lt_of_le_of_lt hge hs.2.2.2.2.2.2.2.1,
        lt_of_le_of_lt hcast hs.2.2.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.2.2.1,
        lt_of_le_of_lt (Nat.add_le_add_left hge _) hs.2.2.2.2.2.2.2.2.2.2.1,
        lt_of_lt_of_le hs.2.2.2.2.2.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_right hinv dist_nonneg),
        hcl_sh⟩
    refine ⟨measure_mono_null hsub_b (measure_union_null h1 h2), h2,
      measure_mono_null hsub_h (measure_union_null h3 h4), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hamp : volume {c : ℂ | Renorm.InfiniteReturns c ∧ Ample c} = 0 :=
      measure_mono_null (fun c ⟨_, ha⟩ => ha) Renorm.Landing.all_ample_null
    have hsub_b : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ ClearDiskDoublingTwin c} ⊆
        ({c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ FixedScaleDoublingTwin c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c}) ∪
        {c : ℂ | Renorm.InfiniteReturns c ∧ Ample c} := by
      intro c ⟨hinf, hrem, hcl⟩
      by_cases ha : Ample c
      · exact Or.inr ⟨hinf, ha⟩
      · left
        rcases clearDiskDoublingTwin_implies_fixedScale_or_dropTwin hinf ha hcl with hfs | hdrop
        · exact Or.inl ⟨hinf, hrem, hfs⟩
        · exact Or.inr ⟨hinf, hrem, hdrop⟩
    have hsub_h : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ ClearDiskDoublingTwin c} ⊆
        ({c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ FixedScaleDoublingTwin c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c}) ∪
        {c : ℂ | Renorm.InfiniteReturns c ∧ Ample c} := by
      intro c ⟨hinf, hh, hcl⟩
      by_cases ha : Ample c
      · exact Or.inr ⟨hinf, ha⟩
      · left
        rcases clearDiskDoublingTwin_implies_fixedScale_or_dropTwin hinf ha hcl with hfs | hdrop
        · exact Or.inl ⟨hinf, hh, hfs⟩
        · exact Or.inr ⟨hinf, hh, hdrop⟩
    exact ⟨measure_mono_null hsub_b (measure_union_null (measure_union_null h1 h2) hamp), h2,
      measure_mono_null hsub_h (measure_union_null (measure_union_null h3 h4) hamp), h4⟩

end

end MandelbrotArea.QuadTransferFixedScaleZeroOffsetDoublingBridge
