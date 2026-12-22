module

public import MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge
public import MandelbrotArea.MarkedWindow

/-!
# Pass 121: Diverging-Scale Shape.Window Extraction, 3-Scale ClearDiskDoublingTwin Sandwich, and DropTwin/Hidden Scale Locks

This module deepens our original quantitative attack on Pass 120's four remaining cells
{remainingBoundary, Periods.hidden} × {ClearDiskDoublingTwin, DropTwin}:

1. Marked.Based → Shape.Window & normalized scale (marked_based_implies_shape_window_and_normalized_scale):
   Bridges Marked.Based (central H).val R (period H - 1) f directly to Marked.Continues H R,
   Punctures.Shape.Window H (Marked.size H R), and the exact normalized scale identity
   Marked.size H R * jac H = Real.sqrt (R * jac H / Marked.spacingCost) / 8.
2. Diverging-scale Shape.Window extraction on fixed-scale clear disks
   (clearDisk_fixed_scale_diverging_shape_window):
   For any InfiniteReturns c and any sequence (n_k, z_k, H_k) with z_k → 0, Stops c (z_k) (n_k) (H_k),
   score c (H_k) → ∞, and clear (central H_k) (ε * dist(c, H_k)) (period H_k - 1 - N),
   Marked.extract produces radii r_k with eventually Punctures.Shape.Window (H_k) (r_k) AND
   r_k * jac (H_k) → ∞.
3. 3-scale quantitative sandwich on ClearDiskDoublingTwin (clearDiskDoublingTwin_exact_scale_sandwich):
   Packages simultaneously: (i) microscopic Jacobian scales (jac H_k)⁻¹ / dist(c, H_k) → 0 and
   (jac G_k)⁻¹ / dist(c, G_k) → 0, (ii) doubling twin G_k inside ball(central H_k, (k+1)⁻¹ * dist(c, H_k)),
   (iii) strict exclusion of all shorter components period U + m_k < period H_k from
   ball(central H_k, (m_k+1)⁻¹ * dist(c, H_k)), and (iv) dist(c, H_k), dist(c, G_k) → infDist c Mᶜ.
4. Combined scale-collapse & period-gap lock on DropTwin (dropTwin_simultaneous_scale_collapse_and_gap_lock):
   Packages period(H_k) - period(G_k) → ∞, period(G_k) → ∞, super-linear twin collapse,
   (jac H_k)⁻¹/dist → 0, (jac G_k)⁻¹/dist → 0, jac → ∞, and terminal H*_k asymptotics.
5. Combined hidden sphere + Jacobian divergence + ClearDiskDoublingTwin/DropTwin lock
   (hidden_clearDiskDoubling_and_dropTwin_sphere_scale_lock):
   On Periods.hidden ∩ coreExceptional ∩ InfiniteReturns, combines R₀ = infDist c Mᶜ > 0,
   ClearDiskDoublingTwin c ∨ DropTwin c, ball c R₀ ⊆ M, maximal-radius derivative pinch, and
   w ∈ sphere c R₀ approached by twin centers with period → ∞, score → ∞, and jac → ∞.
-/

namespace MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge

noncomputable section

open scoped Topology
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
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
open MandelbrotArea.QuadTransferPersistentPairsFirstJumpLimitBridge
open MandelbrotArea.QuadTransferPersistentPairsCascadeHiddenBridge
open MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
open MandelbrotArea.QuadTransferDoublingTwinRigidityBridge
open MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge

/-- Original Theorem 1 (Marked.Based → Shape.Window & normalized scale):
Any Marked.Based (central H).val R (period H - 1) f model yields Marked.Continues H R,
Punctures.Shape.Window H (Marked.size H R), and exact normalized window scale
Marked.size H R * jac H = √(R * jac H / spacingCost) / 8. -/
public theorem marked_based_implies_shape_window_and_normalized_scale
    {H : ↑components} {R : ℝ} {f : ℂ → ℂ}
    (hb : Marked.Based (central H).val R (period H - 1) f) :
    Marked.Continues H R ∧
    Punctures.Shape.Window H (Marked.size H R) ∧
    Marked.size H R * jac H = Real.sqrt (R * jac H / Marked.spacingCost) / 8 := by
  have hcont : Marked.Continues H R := ⟨hb.pos, f, hb.pull, hb.base⟩
  exact ⟨hcont, hcont.window, Marked.normalized hb.pos H⟩

/-- Original Theorem 2 (Diverging-scale Shape.Window extraction on fixed-scale clear disks):
For any InfiniteReturns c, fixed ε > 0, N : ℕ, and any sequence (n_k, z_k, H_k) with z_k → 0,
(quad c)^[n_k] (z_k) = 0, Stops c (z_k) (n_k) (H_k), score c (H_k) → ∞, and
clear (central H_k) (ε * dist(c, H_k)) (period H_k - 1 - N), there exists a radius sequence r_k
such that eventually Punctures.Shape.Window (H_k) (r_k) holds AND r_k * jac (H_k) → ∞. -/
public theorem clearDisk_fixed_scale_diverging_shape_window
    {c : ℂ} {ε : ℝ} (hinf : InfiniteReturns c) (hε : 0 < ε) (N : ℕ)
    {n : ℕ → ℕ} {z : ℕ → ℂ} {H : ℕ → ↑components}
    (hz : Tendsto z atTop (𝓝 0))
    (hzero : ∀ k, (quad c)^[n k] (z k) = 0)
    (hstop : ∀ k, Stops c (z k) (n k) (H k))
    (hsc : Tendsto (fun k => score c (H k)) atTop atTop)
    (hcl : ∀ k, clear (central (H k)).val (ε * dist c (central (H k)).val) (period (H k) - 1 - N)) :
    ∃ r : ℕ → ℝ,
      (∀ᶠ k in atTop, Punctures.Shape.Window (H k) (r k)) ∧
      Tendsto (fun k => r k * jac (H k)) atTop atTop := by
  obtain ⟨δ, r₀, hδ, _, hr₀, hoff⟩ := Ramified.offset_extend hinf hε N
  have hcont : ∀ᶠ k in atTop, Marked.Continues (H k) (δ * dist c (central (H k)).val) := by
    filter_upwards [hz.eventually (Metric.ball_mem_nhds 0 hr₀)] with k hk
    have hzk : ‖z k‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hk
    obtain ⟨f, hb⟩ := hoff hzk (hzero k) (hstop k) (hcl k)
    exact ⟨hb.pos, f, hb.pull, hb.base⟩
  have hprod : Tendsto (fun k => (δ * dist c (central (H k)).val) * jac (H k)) atTop atTop := by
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
    have hmul : Tendsto (fun k => δ * (dist c (central (H k)).val * jac (H k))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hδ hdj
    exact hmul.congr fun k => (mul_assoc δ _ _).symm
  exact Marked.extract hcont hprod

/-- Original Theorem 3 (3-scale quantitative sandwich on ClearDiskDoublingTwin):
Every ClearDiskDoublingTwin c with InfiniteReturns c admits witnesses (H_k, G_k, m_k) satisfying:
- microscopic Jacobian scales: (jac H_k)⁻¹ / dist(c, H_k) → 0, (jac G_k)⁻¹ / dist(c, G_k) → 0,
  jac(H_k) → ∞, jac(G_k) → ∞,
- doubling twin G_k inside ball(central H_k, (k+1)⁻¹ * dist(c, H_k)),
- strict exclusion of all shorter components period U + m_k < period H_k from
  ball(central H_k, (m_k+1)⁻¹ * dist(c, H_k)),
- and dist(c, central H_k) → infDist c Mᶜ, dist(c, central G_k) → infDist c Mᶜ. -/
public theorem clearDiskDoublingTwin_exact_scale_sandwich
    {c : ℂ} (hinf : InfiniteReturns c) (hcl : ClearDiskDoublingTwin c) :
    ∃ (H G : ℕ → ↑components) (m : ℕ → ℕ),
      (∀ k : ℕ,
        k ≤ m k ∧
        period (G k) = 2 * period (H k) ∧
        dist (central (G k)).val (central (H k)).val <
          ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val ∧
        ∀ U : ↑components, period U + m k < period (H k) →
          ((m k : ℝ) + 1)⁻¹ * dist c (central (H k)).val ≤
            dist (central U).val (central (H k)).val) ∧
      Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => (jac (H k))⁻¹ / dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => (jac (G k))⁻¹ / dist c (central (G k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => jac (H k)) atTop atTop ∧
      Tendsto (fun k => jac (G k)) atTop atTop := by
  obtain ⟨A, B, hA, hB, n, z, H, G, m, hspec⟩ := hcl
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.2.1.le) hinv)
  have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
      (Eventually.of_forall fun k => ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).2.1, (hspec k).2.2.2.1.1⟩) hz
    simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
  have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.2.1.dist_eq
    simpa [heq] using hreach
  have hdistGH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val) atTop
        (𝓝 (0 * Metric.infDist c Mᶜ)) := hinv.mul hdistH
    rw [zero_mul] at hp
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.1.le) hp
  have hdistG : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1 := hdistH.sub hdistGH; rw [sub_zero] at h1
    have h2 := hdistH.add hdistGH; rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
    · have := dist_triangle c (central (G k)).val (central (H k)).val; linarith
    · have := dist_triangle c (central (H k)).val (central (G k)).val
      rw [dist_comm (central (H k)).val (central (G k)).val] at this; linarith
  have hsc_to_jac : ∀ {U : ℕ → ↑components},
      Tendsto (fun k => score c (U k)) atTop atTop →
      Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) →
      Tendsto (fun k => (jac (U k))⁻¹ / dist c (central (U k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => jac (U k)) atTop atTop := by
    intro U hsc hdU
    have hprod : Tendsto (fun k => dist c (central (U k)).val * jac (U k)) atTop atTop := by
      rw [tendsto_atTop_atTop] at hsc ⊢
      intro b
      obtain ⟨M, hM⟩ := hsc ((max b 0) ^ 2)
      refine ⟨M, fun k hk => ?_⟩
      have hsq : (max b 0) ^ 2 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2 := by
        simpa [score] using hM k hk
      have hnn : 0 ≤ dist c (central (U k)).val * jac (U k) :=
        mul_nonneg dist_nonneg (jac_pos (U k)).le
      have hle : max b 0 ≤ dist c (central (U k)).val * jac (U k) := by
        nlinarith [le_max_right b 0]
      exact (le_max_left b 0).trans hle
    have hratio : Tendsto (fun k => (jac (U k))⁻¹ / dist c (central (U k)).val) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hprod).congr fun k => by simp [div_eq_mul_inv, mul_comm]
    have hjac : Tendsto (fun k => jac (U k)) atTop atTop := by
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hdU.eventually (gt_mem_nhds (by linarith : Metric.infDist c Mᶜ < Metric.infDist c Mᶜ + 1))).mono fun _ hk => hk.le)
      have hMpos : 0 < Metric.infDist c Mᶜ + 1 := by
        have : 0 ≤ Metric.infDist c Mᶜ := Metric.infDist_nonneg
        linarith
      rw [tendsto_atTop_atTop] at hprod ⊢
      intro b
      obtain ⟨N₂, hN₂⟩ := hprod (max b 0 * (Metric.infDist c Mᶜ + 1))
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
      have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
      have hpos_j : 0 < jac (U k) := jac_pos (U k)
      have h3 : dist c (central (U k)).val * jac (U k) ≤ (Metric.infDist c Mᶜ + 1) * jac (U k) :=
        mul_le_mul_of_nonneg_right h1 hpos_j.le
      have h4 : max b 0 ≤ jac (U k) := by nlinarith
      exact (le_max_left b 0).trans h4
    exact ⟨hratio, hjac⟩
  have hscH : Tendsto (fun k => score c (H k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
  have hscG : Tendsto (fun k => score c (G k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
  obtain ⟨hrH, hjH⟩ := hsc_to_jac hscH hdistH
  obtain ⟨hrG, hjG⟩ := hsc_to_jac hscG hdistG
  refine ⟨H, G, m, fun k => ⟨(hspec k).1, (hspec k).2.2.2.2.2.2.2.2.2.2.1,
    (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.1, fun U hU =>
      Ramified.smaller_dist_offset (hspec k).2.2.2.2.2.2.2.2.2.2.2.2.2 hU⟩,
    hdistH, hdistG, hrH, hrG, hjH, hjG⟩

/-- Original Theorem 4 (Combined scale-collapse & period-gap lock on DropTwin):
Every DropTwin c with InfiniteReturns c admits witnesses with diverging period gap,
super-linear twin collapse, Jacobian scale collapse, and terminal H*_k asymptotics. -/
public theorem dropTwin_simultaneous_scale_collapse_and_gap_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hdrop : DropTwin c) :
    (∃ (H G Hstar : ℕ → ↑components),
      Tendsto (fun k => period (H k) - period (G k)) atTop atTop ∧
      Tendsto (fun k => period (G k)) atTop atTop ∧
      Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (Hstar k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (Hstar k)).val / dist c (central (H k)).val) atTop (𝓝 1)) ∧
    (∃ H G : ℕ → ↑components,
      Tendsto (fun k => (jac (H k))⁻¹ / dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => (jac (G k))⁻¹ / dist c (central (G k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => jac (H k)) atTop atTop ∧
      Tendsto (fun k => jac (G k)) atTop atTop) := by
  obtain ⟨_, _, H, G, Hstar, hgap, hperG, hrat, _, hdHs, hrHs⟩ :=
    dropTwin_diverging_period_gap_and_terminal_lock hinf hdrop
  obtain ⟨H', G', _, _, hrH, hrG, hjH, hjG⟩ :=
    doublingTwin_and_dropTwin_jacobian_scale_collapse hinf (Or.inr hdrop)
  exact ⟨⟨H, G, Hstar, hgap, hperG, hrat, hdHs, hrHs⟩, ⟨H', G', hrH, hrG, hjH, hjG⟩⟩

/-- Original Theorem 5 (Combined hidden sphere + Jacobian divergence + ClearDiskDoublingTwin/DropTwin lock):
For every c ∈ Periods.hidden ∩ coreExceptional with InfiniteReturns c, setting R₀ := infDist c Mᶜ > 0:
- 0 < R₀ and ball c R₀ ⊆ M,
- ∀ n, ‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R₀) * ‖critical n c‖,
- ClearDiskDoublingTwin c ∨ DropTwin c,
- and there exists w ∈ sphere c R₀ approached simultaneously by twin centers (H_m, G_m) with
  period → ∞, score → ∞, and jac → ∞. -/
public theorem hidden_clearDiskDoubling_and_dropTwin_sphere_scale_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hcore : c ∈ coreExceptional) (hh : c ∈ Periods.hidden) :
    let R₀ := Metric.infDist c Mᶜ
    0 < R₀ ∧
    ball c R₀ ⊆ M ∧
    (∀ n : ℕ, ‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R₀) * ‖critical n c‖) ∧
    (ClearDiskDoublingTwin c ∨ DropTwin c) ∧
    (∃ w ∈ Metric.sphere c R₀,
      ∃ H G : ℕ → ↑components,
        Tendsto (fun m => (central (H m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => (central (G m)).val) atTop (𝓝 w) ∧
        Tendsto (fun m => period (H m)) atTop atTop ∧
        Tendsto (fun m => period (G m)) atTop atTop ∧
        Tendsto (fun m => score c (H m)) atTop atTop ∧
        Tendsto (fun m => score c (G m)) atTop atTop ∧
        Tendsto (fun m => jac (H m)) atTop atTop ∧
        Tendsto (fun m => jac (G m)) atTop atTop) := by
  intro R₀
  have hbase := hidden_persistentPairs_deep_return_pinch_and_subregime hinf hcore hh
  have hcomb := persistentPairs_hidden_sphere_twin_and_deriv_cap hinf hcore hh
  have hpp := infiniteReturns_null_iff_persistentPairs_null.2.1 hcore hinf
  have hsub := nonAmple_persistentPairs_clearDiskDoubling_or_dropTwin hinf hcore.2.2.2.2.2.2 hpp
  obtain ⟨w, hw_sph, H, G, hHt, hGt, hpH, hpG, hsH, hsG⟩ := hcomb.2.2
  have hto_jac : ∀ {U : ℕ → ↑components},
      Tendsto (fun m => (central (U m)).val) atTop (𝓝 w) →
      Tendsto (fun m => score c (U m)) atTop atTop →
      Tendsto (fun m => jac (U m)) atTop atTop := by
    intro U hUt hsc
    have hdU : Tendsto (fun m => dist c (central (U m)).val) atTop (𝓝 R₀) := by
      have h1 : Tendsto (fun m => dist c (central (U m)).val) atTop (𝓝 (dist c w)) :=
        tendsto_const_nhds.dist hUt
      have hcw : dist c w = R₀ := by rw [dist_comm]; exact hw_sph
      rwa [hcw] at h1
    have hprod : Tendsto (fun m => dist c (central (U m)).val * jac (U m)) atTop atTop := by
      rw [tendsto_atTop_atTop] at hsc ⊢
      intro b
      obtain ⟨M, hM⟩ := hsc ((max b 0) ^ 2)
      refine ⟨M, fun m hm => ?_⟩
      have hsq : (max b 0) ^ 2 ≤ (dist c (central (U m)).val * jac (U m)) ^ 2 := by
        simpa [score] using hM m hm
      have hnn : 0 ≤ dist c (central (U m)).val * jac (U m) :=
        mul_nonneg dist_nonneg (jac_pos (U m)).le
      have hle : max b 0 ≤ dist c (central (U m)).val * jac (U m) := by
        nlinarith [le_max_right b 0]
      exact (le_max_left b 0).trans hle
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((hdU.eventually (gt_mem_nhds (by linarith : R₀ < R₀ + 1))).mono fun _ hm => hm.le)
    have hMpos : 0 < R₀ + 1 := by linarith [hbase.1]
    rw [tendsto_atTop_atTop] at hprod ⊢
    intro b
    obtain ⟨N₂, hN₂⟩ := hprod (max b 0 * (R₀ + 1))
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have h1 := hN₁ m (le_trans (le_max_left _ _) hm)
    have h2 := hN₂ m (le_trans (le_max_right _ _) hm)
    have hpos_j : 0 < jac (U m) := jac_pos (U m)
    have h3 : dist c (central (U m)).val * jac (U m) ≤ (R₀ + 1) * jac (U m) :=
      mul_le_mul_of_nonneg_right h1 hpos_j.le
    have h4 : max b 0 ≤ jac (U m) := by nlinarith
    exact (le_max_left b 0).trans h4
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hsub,
    ⟨w, hw_sph, H, G, hHt, hGt, hpH, hpG, hsH, hsG, hto_jac hHt hsH, hto_jac hGt hsG⟩⟩

end

end MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge
