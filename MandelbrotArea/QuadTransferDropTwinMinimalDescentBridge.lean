module

public import MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 127: Minimal-Period Descent on `DropTwin` & Unified Fixed-Scale Peer vs. Arbitrarily Deep Cascade Dichotomy

Pass 127 attacks `DropTwin` directly via well-founded minimal-period descent (`Nat.find`)
inside shrinking balls around `H_k` and proves a unified structural theorem across ALL of
`FullPull.PersistentPairs` (`FixedScaleDoublingTwin ∨ DropTwin`):

1. `dropTwin_minimal_period_zero_offset_descent`:
   For every `DropTwin c` with `InfiniteReturns c ∧ ¬Ample c`, choosing a minimum-period
   component `Mmin k` inside `ball (central H_k) (2 * (k+1)⁻¹ * dist(c, H_k))` yields:
   - `period (Mmin k) ≤ period (G k)` and `period (Mmin k) + k < period (H k)`,
   - exact zero-offset clearance `clear (central M_k) (2*R_k - dist(M_k, H_k)) (period M_k - 1)`,
   - `period (Mmin k) → ∞`, `score c (Mmin k) → ∞`, `jac (Mmin k) → ∞`,
     `(jac (Mmin k))⁻¹ / dist(c, M_k) → 0`, `dist(M_k, H_k) / dist(c, H_k) → 0`,
     `dist(c, M_k) → infDist c Mᶜ`,
   - and `1 / (4 * jac (H k)) + 1 / (4 * jac (Mmin k)) ≤ dist(M_k, H_k) < 2 * R_k`.
2. `fixed_scale_zero_offset_peer_package`:
   General reusable engine: ANY component sequence `U : ℕ → ↑components` with
   `score c (U k) → ∞`, `dist c (central U_k) → infDist c Mᶜ`, and fixed-scale zero-offset
   clearance `clear (central U_k) (ε₀ * dist(c, U_k)) (period U_k - 1)` (NO `Stops` or `Slow`
   needed!) satisfies `HasFixedScalePeer c`: diverging-scale `Shape.Window`, exact `3*π/2`
   cardioid area, `score*vol/dist² → 3*π/2`, `vol/dist² → 0`, uniform `localAtom` + `radialTotal`,
   and exact two-sided microscopic period-doubling satellites `1/4 ≤ dist(D_k, U_k)*jac(U_k) < Double.cost + 1`.
3. `dropTwin_fixed_scale_peer_or_strict_cascade_step`:
   On `InfiniteReturns c ∧ ¬Ample c`, any `DropTwin` witness sequence `(n, z, H)` paired with a
   collapsing shorter-period component sequence `U` either yields `HasFixedScalePeer c` OR
   produces a strictly shorter collapsing sequence `U'` (`∀ k, period (U' k) < period (U (φ k))`,
   `period (U' k) + k < period (H (φ k))`, `period U' → ∞`, `score U' → ∞`, `jac U' → ∞`,
   `dist(U', H ∘ φ) / dist(c, H ∘ φ) → 0`).
4. `dropTwin_fixed_scale_peer_or_arbitrary_depth_cascade`:
   By induction on `d : ℕ`, EVERY `DropTwin c` with `InfiniteReturns c ∧ ¬Ample c` either
   satisfies `HasFixedScalePeer c` OR admits arbitrarily deep (`∀ d : ℕ`) strict period-drop
   cascades `U : Fin (d + 1) → ℕ → ↑components` collapsing super-linearly to `H_k`.
5. `persistentPairs_unified_fixed_scale_peer_or_deep_cascade`:
   Unifies Pass 125–126 (`FixedScaleDoublingTwin → HasFixedScalePeer`) with Theorem 4:
   EVERY `c` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c` satisfies
   `HasFixedScalePeer c ∨ DeepDropCascade c`, sharpening the measure-zero criterion for
   `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`.
-/

namespace MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge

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
open MandelbrotArea.QuadTransferFixedScaleZeroOffsetDoublingBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge

/-- Unified fixed-scale zero-offset peer package at parameter `c`:
a sequence of high-score components `U_k` approaching `infDist c Mᶜ` with diverging-scale
`Shape.Window`, exact `3*π/2` cardioid area, uniform `localAtom` + `radialTotal`, and
exact two-sided microscopic period-doubling satellites `D_k`. -/
@[expose] public def HasFixedScalePeer (c : ℂ) : Prop :=
  ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
    Tendsto (fun k => jac (U k) ^ 2 * volume.real (U k).val) atTop (𝓝 (3 * π / 2)) ∧
    Tendsto (fun k => score c (U k) * volume.real (U k).val /
      dist c (central (U k)).val ^ 2) atTop (𝓝 (3 * π / 2)) ∧
    Tendsto (fun k => volume.real (U k).val / dist c (central (U k)).val ^ 2) atTop (𝓝 0) ∧
    TendstoUniformlyOn (fun k => Shape.localAtom (U k)) scaledRadial atTop {w : ℂ | ‖w‖ = 1} ∧
    HasSum (fun j => -2 * ((limUnder atTop (fun k => Shape.mass (U k) j) : ℝ) : ℂ))
      Shape.radialTotal ∧
    (∀ᶠ k in atTop,
      period (D k) = 2 * period (U k) ∧
      1 / 4 ≤ dist (central (D k)).val (central (U k)).val * jac (U k) ∧
      dist (central (D k)).val (central (U k)).val * jac (U k) < Double.cost + 1 ∧
      jac (U k) < 4 * (Double.cost + 1) * jac (D k)) ∧
    Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))

/-- Arbitrarily deep strict period-drop cascade on `DropTwin c`:
for every depth `d : ℕ`, there exist `H` and `d + 1` strictly descending component sequences
`U : Fin (d + 1) → ℕ → ↑components` collapsing super-linearly to `H` with diverging period,
score, and Jacobian. -/
@[expose] public def DeepDropCascade (c : ℂ) : Prop :=
  DropTwin c ∧
  ∀ d : ℕ, ∃ (H : ℕ → ↑components) (U : Fin (d + 1) → ℕ → ↑components),
    (∀ (i : Fin d) (k : ℕ), period (U i.succ k) < period (U i.castSucc k)) ∧
    (∀ (i : Fin (d + 1)) (k : ℕ), period (U i k) + k < period (H k)) ∧
    (∀ i : Fin (d + 1), Tendsto (fun k => period (U i k)) atTop atTop) ∧
    (∀ i : Fin (d + 1), Tendsto (fun k => score c (U i k)) atTop atTop) ∧
    (∀ i : Fin (d + 1), Tendsto (fun k => jac (U i k)) atTop atTop) ∧
    (∀ i : Fin (d + 1), Tendsto (fun k => dist (central (U i k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0)) ∧
    (∀ i : Fin (d + 1), Tendsto (fun k => dist c (central (U i k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)))

private lemma inv_succ_tendsto_zero :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma dist_mul_jac_atTop_of_score {c : ℂ} {U : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop) :
    Tendsto (fun k => dist c (central (U k)).val * jac (U k)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hsc ⊢
  intro b
  obtain ⟨M, hM⟩ := hsc ((max b 0) ^ 2)
  refine ⟨M, fun k hk => ?_⟩
  have hsq : (max b 0) ^ 2 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2 := by
    simpa [score] using hM k hk
  have hnn : 0 ≤ dist c (central (U k)).val * jac (U k) :=
    mul_nonneg dist_nonneg (jac_pos (U k)).le
  have hle : max b 0 ≤ dist c (central (U k)).val * jac (U k) := by nlinarith [le_max_right b 0]
  exact (le_max_left b 0).trans hle

private lemma jac_atTop_of_score_and_dist_le {c : ℂ} {U : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop)
    (hdist : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))) :
    Tendsto (fun k => jac (U k)) atTop atTop ∧
    Tendsto (fun k => (jac (U k))⁻¹ / dist c (central (U k)).val) atTop (𝓝 0) := by
  have hdj := dist_mul_jac_atTop_of_score hsc
  have hinv_dj : Tendsto (fun k => (dist c (central (U k)).val * jac (U k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdj
  have hratio : Tendsto (fun k => (jac (U k))⁻¹ / dist c (central (U k)).val) atTop (𝓝 0) := by
    refine hinv_dj.congr fun k => ?_
    rw [mul_inv, div_eq_mul_inv, mul_comm]
  have hjac : Tendsto (fun k => jac (U k)) atTop atTop := by
    have hbd : ∀ᶠ k in atTop, dist c (central (U k)).val ≤ Metric.infDist c Mᶜ + 1 :=
      hdist.eventually (ge_mem_nhds (by linarith))
    have hpos : 0 < Metric.infDist c Mᶜ + 1 := by linarith [Metric.infDist_nonneg (x := c) (s := Mᶜ)]
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hbd
    obtain ⟨K₂, hK₂⟩ := tendsto_atTop_atTop.mp hdj ((max b 0) * (Metric.infDist c Mᶜ + 1))
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hd_le := hK₁ k (le_trans (le_max_left _ _) hk)
    have hdj_ge := hK₂ k (le_trans (le_max_right _ _) hk)
    have h1 : (max b 0) * (Metric.infDist c Mᶜ + 1) ≤ (Metric.infDist c Mᶜ + 1) * jac (U k) := by
      calc (max b 0) * (Metric.infDist c Mᶜ + 1)
          ≤ dist c (central (U k)).val * jac (U k) := hdj_ge
        _ ≤ (Metric.infDist c Mᶜ + 1) * jac (U k) :=
            mul_le_mul_of_nonneg_right hd_le (jac_pos (U k)).le
    have h2 : max b 0 ≤ jac (U k) := by nlinarith
    exact (le_max_left b 0).trans h2
  exact ⟨hjac, hratio⟩

/-- Original Theorem 1 (Minimal-period zero-offset descent on `DropTwin`):
For every `DropTwin c` with `InfiniteReturns c ∧ ¬Ample c`, choosing a minimum-period
component `Mmin k` in `ball (central H_k) (2 * (k+1)⁻¹ * dist(c, H_k))` yields exact
zero-offset clearance on `ball (central M_k) (2*R_k - dist(M_k, H_k))`, diverging period gap
`period (Mmin k) + k < period (H k)`, `period (Mmin k) → ∞`, `score c (Mmin k) → ∞`, `jac (Mmin k) → ∞`,
`dist(M_k, H_k) / dist(c, H_k) → 0`, `dist(c, M_k) → infDist c Mᶜ`, and universal center
separation `1/(4*jac H_k) + 1/(4*jac M_k) ≤ dist(M_k, H_k) < 2*R_k`. -/
public theorem dropTwin_minimal_period_zero_offset_descent
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hdrop : DropTwin c) :
    ∃ (H G Mmin : ℕ → ↑components),
      let R : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val
      (∀ k,
        period (Mmin k) ≤ period (G k) ∧
        period (Mmin k) + k < period (H k) ∧
        dist (central (Mmin k)).val (central (H k)).val < 2 * R k ∧
        0 < 2 * R k - dist (central (Mmin k)).val (central (H k)).val ∧
        clear (central (Mmin k)).val (2 * R k - dist (central (Mmin k)).val (central (H k)).val)
          (period (Mmin k) - 1) ∧
        1 / (4 * jac (H k)) + 1 / (4 * jac (Mmin k)) ≤
          dist (central (Mmin k)).val (central (H k)).val) ∧
      Tendsto (fun k => period (Mmin k)) atTop atTop ∧
      Tendsto (fun k => score c (Mmin k)) atTop atTop ∧
      Tendsto (fun k => jac (Mmin k)) atTop atTop ∧
      Tendsto (fun k => (jac (Mmin k))⁻¹ / dist c (central (Mmin k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist (central (Mmin k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (Mmin k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
  obtain ⟨A, B, hA, hB, n, z, H, G, hspec⟩ := hdrop
  let R : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ * dist c (central (H k)).val
  have hpos_distH : ∀ k, 0 < dist c (central (H k)).val := fun k => by
    rw [(hspec k).2.2.2.2.1.dist_eq]
    exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
  have hR_pos : ∀ k, 0 < R k := fun k => mul_pos (by positivity) (hpos_distH k)
  -- For each k, pick minimum period in ball (central H_k) (2 * R k) via Nat.find
  have hex_min : ∀ k : ℕ, ∃ p : ℕ, ∃ U : ↑components,
      period U = p ∧ (central U).val ∈ ball (central (H k)).val (2 * R k) := by
    intro k
    refine ⟨period (G k), G k, rfl, ?_⟩
    rw [Metric.mem_ball]
    have h1 := (hspec k).2.2.2.2.2.2.2.2.2.2
    linarith [hR_pos k]
  classical
  let pmin : ℕ → ℕ := fun k => Nat.find (hex_min k)
  have hpmin_spec : ∀ k, ∃ U : ↑components,
      period U = pmin k ∧ (central U).val ∈ ball (central (H k)).val (2 * R k) :=
    fun k => Nat.find_spec (hex_min k)
  choose Mmin hM_per hM_ball using hpmin_spec
  have hM_le_G : ∀ k, period (Mmin k) ≤ period (G k) := by
    intro k
    rw [hM_per k]
    refine Nat.find_min' (hex_min k) ⟨G k, rfl, ?_⟩
    rw [Metric.mem_ball]
    have h1 := (hspec k).2.2.2.2.2.2.2.2.2.2
    linarith [hR_pos k]
  have hM_clear_big : ∀ k, ∀ w ∈ ball (central (H k)).val (2 * R k),
      ∀ i < period (Mmin k) - 1, critical i w ≠ 0 := by
    intro k w hw i hi hcrit
    obtain ⟨U, hU_val, hU_dvd⟩ := LocalSize.hit hcrit
    have hU_le : period U ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hU_dvd
    have hU_lt : period U < pmin k := by rw [← hM_per k]; omega
    exact Nat.find_min (hex_min k) hU_lt ⟨U, rfl, hU_val ▸ hw⟩
  have hM_point : ∀ k,
      period (Mmin k) ≤ period (G k) ∧
      period (Mmin k) + k < period (H k) ∧
      dist (central (Mmin k)).val (central (H k)).val < 2 * R k ∧
      0 < 2 * R k - dist (central (Mmin k)).val (central (H k)).val ∧
      clear (central (Mmin k)).val (2 * R k - dist (central (Mmin k)).val (central (H k)).val)
        (period (Mmin k) - 1) ∧
      1 / (4 * jac (H k)) + 1 / (4 * jac (Mmin k)) ≤
        dist (central (Mmin k)).val (central (H k)).val := by
    intro k
    have hdist_lt : dist (central (Mmin k)).val (central (H k)).val < 2 * R k :=
      Metric.mem_ball.mp (hM_ball k)
    have hgap : period (Mmin k) + k < period (H k) := by
      have hG_drop := (hspec k).2.2.2.2.2.2.2.2.2.1
      have hMG := hM_le_G k
      omega
    have hne : Mmin k ≠ H k := by
      intro heq
      rw [heq] at hgap
      omega
    have hcl : clear (central (Mmin k)).val (2 * R k - dist (central (Mmin k)).val (central (H k)).val)
        (period (Mmin k) - 1) := by
      intro w hw i hi hcrit
      have hw_big : w ∈ ball (central (H k)).val (2 * R k) := by
        rw [Metric.mem_ball] at hw ⊢
        calc dist w (central (H k)).val
            ≤ dist w (central (Mmin k)).val + dist (central (Mmin k)).val (central (H k)).val :=
              dist_triangle _ _ _
          _ < (2 * R k - dist (central (Mmin k)).val (central (H k)).val) +
                dist (central (Mmin k)).val (central (H k)).val := by linarith
          _ = 2 * R k := by ring
      exact hM_clear_big k w hw_big i hi hcrit
    exact ⟨hM_le_G k, hgap, hdist_lt, by linarith, hcl,
      (distinct_components_center_separation hne).1⟩
  -- Prove period (Mmin k) → ∞ and score c (Mmin k) → ∞ via Ramified.avoid
  have hper_sc : ∀ N : ℕ, ∀ᶠ k in atTop, N < period (Mmin k) ∧ (N : ℝ) < score c (Mmin k) := by
    intro N
    have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfin_sc : {U : ↑components | score c U ≤ (N : ℝ) + 1}.Finite :=
      not_infinite.mp fun hi => hna (infinite_scores hposN hi)
    have hfin : ({U : ↑components | period U ≤ N} ∪
        {U : ↑components | score c U ≤ (N : ℝ) + 1}).Finite :=
      (Ramified.finite N).union hfin_sc
    obtain ⟨δ, hδ_pos, havoid⟩ := Ramified.avoid hinf hfin
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 / δ))
    rw [eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have h2inv_lt : 2 * ((k : ℝ) + 1)⁻¹ < δ := by
      have h1 : 2 / δ < (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h2 : 2 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp h1
      rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
      linarith
    have hz_lt : ‖z k‖ < δ := lt_trans (hspec k).2.1 (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
    have hdist_lt : dist (central (Mmin k)).val (central (H k)).val < δ * dist c (central (H k)).val := by
      have h1 := (hM_point k).2.2.1
      have h2 : 2 * R k = (2 * ((k : ℝ) + 1)⁻¹) * dist c (central (H k)).val := by dsimp only [R]; ring
      rw [h2] at h1
      exact lt_trans h1 (mul_lt_mul_of_pos_right h2inv_lt (hpos_distH k))
    have hnot := havoid (hspec k).2.2.1.1 hz_lt (hspec k).2.2.2.2.1 (Mmin k) hdist_lt
    refine ⟨lt_of_not_ge fun hle => hnot (Or.inl hle), ?_⟩
    have hgt : (N : ℝ) + 1 < score c (Mmin k) := lt_of_not_ge fun hle => hnot (Or.inr hle)
    linarith
  have hM_per_top : Tendsto (fun k => period (Mmin k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hper_sc N)
    exact ⟨K, fun k hk => (hK k hk).1.le⟩
  have hM_sc_top : Tendsto (fun k => score c (Mmin k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hper_sc N)
    exact ⟨K, fun k hk => le_trans hN.le (hK k hk).2.le⟩
  have hratio_MH : Tendsto (fun k => dist (central (Mmin k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0) := by
    have h2inv : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using inv_succ_tendsto_zero.const_mul 2
    refine squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_) h2inv
    rw [div_le_iff₀ (hpos_distH k)]
    have h1 := (hM_point k).2.2.1.le
    dsimp only [R] at h1
    linarith
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) inv_succ_tendsto_zero)
  have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
      (Eventually.of_forall fun k =>
        ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩) hz
    simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
  have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.1.dist_eq
    simpa [heq] using hreach
  have hdistMH : Tendsto (fun k => dist (central (Mmin k)).val (central (H k)).val) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k => (dist (central (Mmin k)).val (central (H k)).val /
        dist c (central (H k)).val) * dist c (central (H k)).val) atTop
        (𝓝 (0 * Metric.infDist c Mᶜ)) := hratio_MH.mul hdistH
    rw [zero_mul] at hmul
    exact hmul.congr fun k => div_mul_cancel₀ _ (hpos_distH k).ne'
  have hdistM : Tendsto (fun k => dist c (central (Mmin k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1 := hdistH.sub hdistMH; rw [sub_zero] at h1
    have h2 := hdistH.add hdistMH; rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
    · have htr := dist_triangle c (central (Mmin k)).val (central (H k)).val
      linarith
    · have htr := dist_triangle c (central (H k)).val (central (Mmin k)).val
      rw [dist_comm (central (H k)).val (central (Mmin k)).val] at htr
      linarith
  obtain ⟨hM_jac_top, hM_inv_jac⟩ := jac_atTop_of_score_and_dist_le hM_sc_top hdistM
  exact ⟨H, G, Mmin, hM_point, hM_per_top, hM_sc_top, hM_jac_top, hM_inv_jac, hratio_MH, hdistM⟩

/-- Original Theorem 2 (Reusable Fixed-Scale Zero-Offset Peer Extraction Engine):
ANY sequence `U : ℕ → ↑components` with `score c (U k) → ∞`, `dist c (central U_k) → infDist c Mᶜ`,
and fixed-scale zero-offset clearance `clear (central U_k) (ε₀ * dist(c, U_k)) (period U_k - 1)`
(no `Stops` or `Slow` needed!) unconditionally yields `HasFixedScalePeer c`. -/
public theorem fixed_scale_zero_offset_peer_package
    {c : ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {U : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop)
    (hdist : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)))
    (hcl : ∀ᶠ k in atTop,
      clear (central (U k)).val (ε₀ * dist c (central (U k)).val) (period (U k) - 1)) :
    HasFixedScalePeer c := by
  have hdj := dist_mul_jac_atTop_of_score hsc
  have hrad_jac : Tendsto (fun k => (ε₀ * dist c (central (U k)).val) * jac (U k)) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop hε₀ hdj).congr fun k => (mul_assoc ε₀ _ _).symm
  obtain ⟨r, hwin, hrjac⟩ := Peers.extract hcl hrad_jac
  have harea : Tendsto (fun k => jac (U k) ^ 2 * volume.real (U k).val) atTop (𝓝 (3 * π / 2)) :=
    Peers.area_limit hcl hrad_jac
  obtain ⟨hatom, hrad⟩ := Peers.radial hcl hrad_jac
  have hsc_vol : Tendsto (fun k => score c (U k) * volume.real (U k).val /
      dist c (central (U k)).val ^ 2) atTop (𝓝 (3 * π / 2)) := by
    have hpos_d : ∀ᶠ k in atTop, 0 < dist c (central (U k)).val := by
      filter_upwards [hsc.eventually (eventually_gt_atTop 0)] with k hk
      by_contra hle
      push Not at hle
      have h0 : dist c (central (U k)).val = 0 := le_antisymm hle dist_nonneg
      have hs0 : score c (U k) = 0 := by simp [score, h0]
      linarith
    refine harea.congr' ?_
    filter_upwards [hpos_d] with k hd
    have hsc_eq : score c (U k) = (dist c (central (U k)).val * jac (U k)) ^ 2 := rfl
    rw [hsc_eq, mul_pow]
    field_simp [hd.ne']
  have hvol_zero : Tendsto (fun k => volume.real (U k).val /
      dist c (central (U k)).val ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k => (score c (U k) * volume.real (U k).val /
        dist c (central (U k)).val ^ 2) * (score c (U k))⁻¹) atTop (𝓝 ((3 * π / 2) * 0)) :=
      hsc_vol.mul (tendsto_inv_atTop_zero.comp hsc)
    rw [mul_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hsc.eventually (eventually_gt_atTop 0)] with k hk
    field_simp [hk.ne']
  choose D hD_per hD_dist using fun k => Double.witness (U k)
  have hlarge : ∀ᶠ k in atTop, Double.cost + 1 < 8 * (r k * jac (U k)) :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) hrjac).eventually
      (eventually_gt_atTop (Double.cost + 1))
  have hD_pack : ∀ᶠ k in atTop,
      period (D k) = 2 * period (U k) ∧
      1 / 4 ≤ dist (central (D k)).val (central (U k)).val * jac (U k) ∧
      dist (central (D k)).val (central (U k)).val * jac (U k) < Double.cost + 1 ∧
      jac (U k) < 4 * (Double.cost + 1) * jac (D k) := by
    filter_upwards [hwin, hlarge] with k hwk hlg
    have hjacU : 0 < jac (U k) := jac_pos (U k)
    have hin : (central (D k)).val ∈ ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball]
      have hlt : dist (central (D k)).val (central (U k)).val * jac (U k) < (8 * r k) * jac (U k) := by
        linarith [hD_dist k]
      exact lt_of_mul_lt_mul_right hlt hjacU.le
    have hdbl : period (D k) = 2 * period (U k) := by
      rcases hD_per k with hlt | heq
      · exfalso
        have hcl0 : clear (central (U k)).val (8 * r k) (period (U k) - 1 - 0) := by
          simpa [Nat.sub_zero] using hwk.free
        have hge := Ramified.smaller_dist_offset hcl0 (by omega : period (D k) + 0 < period (U k))
        exact (Metric.mem_ball.mp hin).not_ge hge
      · exact heq
    have hne : D k ≠ U k := by
      intro hs; rw [hs] at hdbl; have := period_pos (U k); omega
    have hsep := distinct_components_center_separation hne
    have hjacD : 0 < jac (D k) := jac_pos (D k)
    have hjac_cmp : jac (U k) < 4 * (Double.cost + 1) * jac (D k) := by
      have hlo : 1 / (4 * jac (D k)) ≤ dist (central (D k)).val (central (U k)).val := by
        have : 0 < 1 / (4 * jac (U k)) := div_pos one_pos (by linarith)
        linarith [hsep.1]
      have hhi : dist (central (D k)).val (central (U k)).val < (Double.cost + 1) / jac (U k) :=
        (lt_div_iff₀ hjacU).mpr (hD_dist k)
      have h1 : 1 / (4 * jac (D k)) < (Double.cost + 1) / jac (U k) := lt_of_le_of_lt hlo hhi
      rw [div_lt_div_iff₀ (by positivity) hjacU] at h1
      linarith
    exact ⟨hdbl, hsep.2, hD_dist k, hjac_cmp⟩
  exact ⟨U, D, r, hwin, hrjac, harea, hsc_vol, hvol_zero, hatom, hrad, hD_pack, hdist⟩

/-- Original Theorem 3 (One-step fixed-scale peer vs. strict period-drop cascade on `DropTwin`):
Given a `DropTwin` witness `(n, z, H)` and any collapsing shorter-period component sequence `U`
with `period (U k) + k < period (H k)`, `dist(U_k, H_k) / dist(c, H_k) → 0`, `score c (U k) → ∞`,
`dist c (central U_k) → infDist c Mᶜ`: EITHER `HasFixedScalePeer c` holds, OR there exist a
strictly increasing subsequence `φ` and a strictly shorter collapsing sequence `U'` with
`∀ k, period (U' k) < period (U (φ k))`, `period (U' k) + k < period (H (φ k))`,
`period U' → ∞`, `score U' → ∞`, `jac U' → ∞`, `dist(U', H ∘ φ) / dist(c, H ∘ φ) → 0`,
and `dist(c, U') → infDist c Mᶜ`. -/
public theorem dropTwin_fixed_scale_peer_or_strict_cascade_step
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c)
    {n : ℕ → ℕ} {z : ℕ → ℂ} {H U : ℕ → ↑components}
    (hn : ∀ k, 0 < n k)
    (hz : Tendsto z atTop (𝓝 0))
    (hzero : ∀ k, (quad c)^[n k] (z k) = 0)
    (hstop : ∀ k, Stops c (z k) (n k) (H k))
    (hgap : ∀ k, period (U k) + k < period (H k))
    (hscU : Tendsto (fun k => score c (U k)) atTop atTop)
    (hratU : Tendsto (fun k => dist (central (U k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0))
    (hdistU : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))) :
    HasFixedScalePeer c ∨
    ∃ (φ : ℕ → ℕ) (U' : ℕ → ↑components),
      StrictMono φ ∧
      (∀ k, period (U' k) < period (U (φ k))) ∧
      (∀ k, period (U' k) + k < period (H (φ k))) ∧
      Tendsto (fun k => period (U' k)) atTop atTop ∧
      Tendsto (fun k => score c (U' k)) atTop atTop ∧
      Tendsto (fun k => jac (U' k)) atTop atTop ∧
      Tendsto (fun k => dist (central (U' k)).val (central (H (φ k))).val /
        dist c (central (H (φ k))).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (U' k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
  by_cases hfix : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∃ᶠ j in atTop, clear (central (U j)).val (ε₀ * dist c (central (U j)).val) (period (U j) - 1)
  · left
    obtain ⟨ε₀, hε₀, hfreq⟩ := hfix
    obtain ⟨φ, hφ_mono, hφ_cl⟩ := Filter.extraction_of_frequently_atTop hfreq
    exact fixed_scale_zero_offset_peer_package hε₀ (hscU.comp hφ_mono.tendsto_atTop)
      (hdistU.comp hφ_mono.tendsto_atTop) (Eventually.of_forall hφ_cl)
  · right
    push Not at hfix
    have hpos_distH : ∀ j, 0 < dist c (central (H j)).val := fun j => by
      rw [(hstop j).dist_eq]
      exact Ramified.positive hinf (hn j) (hzero j)
    have hreach : Tendsto (fun j => reach c (z j) (n j)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
        (Eventually.of_forall fun j => ⟨hinf.exceptional_mem, hn j, hzero j⟩) hz
      simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
    have hdistH : Tendsto (fun j => dist c (central (H j)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have heq : (fun j => dist c (central (H j)).val) = (fun j => reach c (z j) (n j)) :=
        funext fun j => (hstop j).dist_eq
      simpa [heq] using hreach
    -- For each k and threshold m, find j ≥ m and U' with all properties
    have hstep : ∀ k m : ℕ, ∃ j : ℕ, m ≤ j ∧ k ≤ j ∧
        ∃ W : ↑components,
          period W < period (U j) ∧
          k < period W ∧
          (k : ℝ) < score c W ∧
          dist (central W).val (central (H j)).val / dist c (central (H j)).val <
            ((k : ℝ) + 1)⁻¹ := by
      intro k m
      have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfin_sc : {V : ↑components | score c V ≤ (k : ℝ) + 1}.Finite :=
        not_infinite.mp fun hi => hna (infinite_scores hposk hi)
      have hfin : ({V : ↑components | period V ≤ k} ∪
          {V : ↑components | score c V ≤ (k : ℝ) + 1}).Finite :=
        (Ramified.finite k).union hfin_sc
      obtain ⟨δ, hδ_pos, havoid⟩ := Ramified.avoid hinf hfin
      let η : ℝ := min (((k : ℝ) + 1)⁻¹) δ
      have hη_pos : 0 < η := lt_min (by positivity) hδ_pos
      let ε₀ : ℝ := η / 4
      have hε₀_pos : 0 < ε₀ := by positivity
      have hev_not : ∀ᶠ j in atTop,
          ¬ clear (central (U j)).val (ε₀ * dist c (central (U j)).val) (period (U j) - 1) :=
        hfix ε₀ hε₀_pos
      have hev_z : ∀ᶠ j in atTop, ‖z j‖ < δ := by
        filter_upwards [hz.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with j hj
        simpa [Metric.mem_ball, dist_zero_right] using hj
      have hev_rat : ∀ᶠ j in atTop,
          dist (central (U j)).val (central (H j)).val / dist c (central (H j)).val <
            min (η / 2) 1 := by
        have hpos_m : 0 < min (η / 2) 1 := lt_min (by positivity) zero_lt_one
        filter_upwards [hratU.eventually (Metric.ball_mem_nhds 0 hpos_m)] with j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg dist_nonneg)] at hj
        exact hj
      have hev_all := (hev_not.and (hev_z.and hev_rat)).and (eventually_ge_atTop (max m k))
      obtain ⟨j, ⟨hnot, hz_j, hrat_j⟩, hge_j⟩ := hev_all.exists
      unfold clear at hnot
      push Not at hnot
      obtain ⟨w, hw_ball, i, hi_lt, hcrit⟩ := hnot
      obtain ⟨W, hW_val, hW_dvd⟩ := LocalSize.hit hcrit
      have hW_per_lt : period W < period (U j) := by
        have := Nat.le_of_dvd (Nat.succ_pos i) hW_dvd
        omega
      have hdist_UH_le1 : dist (central (U j)).val (central (H j)).val < dist c (central (H j)).val := by
        have h1 : dist (central (U j)).val (central (H j)).val / dist c (central (H j)).val < 1 :=
          lt_of_lt_of_le hrat_j (min_le_right _ _)
        exact (div_lt_one (hpos_distH j)).mp h1
      have hdist_cU_le : dist c (central (U j)).val ≤ 2 * dist c (central (H j)).val := by
        have htr := dist_triangle c (central (H j)).val (central (U j)).val
        rw [dist_comm (central (H j)).val (central (U j)).val] at htr
        linarith
      have hdist_WU : dist (central W).val (central (U j)).val <
          ε₀ * dist c (central (U j)).val := by
        rw [hW_val]; exact Metric.mem_ball.mp hw_ball
      have hdist_UH : dist (central (U j)).val (central (H j)).val <
          (η / 2) * dist c (central (H j)).val :=
        (div_lt_iff₀ (hpos_distH j)).mp (lt_of_lt_of_le hrat_j (min_le_left _ _))
      have hdist_WH : dist (central W).val (central (H j)).val <
          η * dist c (central (H j)).val := by
        have htr := dist_triangle (central W).val (central (U j)).val (central (H j)).val
        have h1 : ε₀ * dist c (central (U j)).val ≤ (η / 2) * dist c (central (H j)).val := by
          dsimp only [ε₀]; nlinarith
        linarith
      have hdist_δ : dist (central W).val (central (H j)).val < δ * dist c (central (H j)).val :=
        lt_of_lt_of_le hdist_WH (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)
      have hnotT := havoid (hzero j) hz_j (hstop j) W hdist_δ
      have hk_perW : k < period W := lt_of_not_ge fun hle => hnotT (Or.inl hle)
      have hk_scW : (k : ℝ) < score c W := by
        have hgt : (k : ℝ) + 1 < score c W := lt_of_not_ge fun hle => hnotT (Or.inr hle)
        linarith
      have hrat_WH : dist (central W).val (central (H j)).val / dist c (central (H j)).val <
          ((k : ℝ) + 1)⁻¹ := by
        rw [div_lt_iff₀ (hpos_distH j)]
        exact lt_of_lt_of_le hdist_WH (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
      exact ⟨j, le_trans (le_max_left _ _) hge_j, le_trans (le_max_right _ _) hge_j,
        W, hW_per_lt, hk_perW, hk_scW, hrat_WH⟩
    choose nextJ hnextJ_ge hnextJ_k hnextW using hstep
    let φ : ℕ → ℕ := Nat.rec (nextJ 0 0) (fun k prev => nextJ (k + 1) (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      change φ k < nextJ (k + 1) (φ k + 1)
      have := hnextJ_ge (k + 1) (φ k + 1)
      omega
    have hφ_ge_k : ∀ k, k ≤ φ k := fun k => by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k => exact hnextJ_k (k + 1) (φ k + 1)
    have hW_ex : ∀ k, ∃ W : ↑components,
        period W < period (U (φ k)) ∧
        k < period W ∧
        (k : ℝ) < score c W ∧
        dist (central W).val (central (H (φ k))).val / dist c (central (H (φ k))).val <
          ((k : ℝ) + 1)⁻¹ := fun k => by
      cases k with
      | zero => exact hnextW 0 0
      | succ k => exact hnextW (k + 1) (φ k + 1)
    choose U' hU'_per_lt hU'_per_gt hU'_sc_gt hU'_rat using hW_ex
    have hU'_gap : ∀ k, period (U' k) + k < period (H (φ k)) := fun k => by
      have h1 := hU'_per_lt k
      have h2 := hgap (φ k)
      have h3 := hφ_ge_k k
      omega
    have hU'_per_top : Tendsto (fun k => period (U' k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hU'_per_gt k).le) tendsto_id
    have hU'_sc_top : Tendsto (fun k => score c (U' k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hU'_sc_gt k).le) tendsto_natCast_atTop_atTop
    have hU'_rat_zero : Tendsto (fun k => dist (central (U' k)).val (central (H (φ k))).val /
        dist c (central (H (φ k))).val) atTop (𝓝 0) :=
      squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg)
        (fun k => (hU'_rat k).le) inv_succ_tendsto_zero
    have hdistH_φ : Tendsto (fun k => dist c (central (H (φ k))).val) atTop (𝓝 (Metric.infDist c Mᶜ)) :=
      hdistH.comp hφ_mono.tendsto_atTop
    have hdistU'H : Tendsto (fun k => dist (central (U' k)).val (central (H (φ k))).val) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k => (dist (central (U' k)).val (central (H (φ k))).val /
          dist c (central (H (φ k))).val) * dist c (central (H (φ k))).val) atTop
          (𝓝 (0 * Metric.infDist c Mᶜ)) := hU'_rat_zero.mul hdistH_φ
      rw [zero_mul] at hmul
      exact hmul.congr fun k => div_mul_cancel₀ _ (hpos_distH (φ k)).ne'
    have hdistU' : Tendsto (fun k => dist c (central (U' k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have h1 := hdistH_φ.sub hdistU'H; rw [sub_zero] at h1
      have h2 := hdistH_φ.add hdistU'H; rw [add_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
      · have htr := dist_triangle c (central (U' k)).val (central (H (φ k))).val
        linarith
      · have htr := dist_triangle c (central (H (φ k))).val (central (U' k)).val
        rw [dist_comm (central (H (φ k))).val (central (U' k)).val] at htr
        linarith
    obtain ⟨hU'_jac_top, _⟩ := jac_atTop_of_score_and_dist_le hU'_sc_top hdistU'
    exact ⟨φ, U', hφ_mono, hU'_per_lt, hU'_gap, hU'_per_top, hU'_sc_top, hU'_jac_top,
      hU'_rat_zero, hdistU'⟩

/-- Original Theorem 4 (Arbitrary-depth cascade vs. fixed-scale peer dichotomy on `DropTwin`):
Every `DropTwin c` with `InfiniteReturns c ∧ ¬Ample c` satisfies
`HasFixedScalePeer c ∨ DeepDropCascade c`. -/
public theorem dropTwin_fixed_scale_peer_or_arbitrary_depth_cascade
    {c : ℂ} (hinf : InfiniteReturns c) (hna : ¬Ample c) (hdrop : DropTwin c) :
    HasFixedScalePeer c ∨ DeepDropCascade c := by
  by_cases hpeer : HasFixedScalePeer c
  · exact Or.inl hpeer
  · right
    refine ⟨hdrop, fun d => ?_⟩
    -- Prove by induction on d that we can build a strict cascade of depth d + 1
    -- carrying along the DropTwin witness (n, z, H)
    suffices h_ind : ∀ d : ℕ, ∃ (n : ℕ → ℕ) (z : ℕ → ℂ) (H : ℕ → ↑components)
        (U : Fin (d + 1) → ℕ → ↑components),
        (∀ k, 0 < n k) ∧
        Tendsto z atTop (𝓝 0) ∧
        (∀ k, (quad c)^[n k] (z k) = 0) ∧
        (∀ k, Stops c (z k) (n k) (H k)) ∧
        (∀ (i : Fin d) (k : ℕ), period (U i.succ k) < period (U i.castSucc k)) ∧
        (∀ (i : Fin (d + 1)) (k : ℕ), period (U i k) + k < period (H k)) ∧
        (∀ i : Fin (d + 1), Tendsto (fun k => period (U i k)) atTop atTop) ∧
        (∀ i : Fin (d + 1), Tendsto (fun k => score c (U i k)) atTop atTop) ∧
        (∀ i : Fin (d + 1), Tendsto (fun k => jac (U i k)) atTop atTop) ∧
        (∀ i : Fin (d + 1), Tendsto (fun k => dist (central (U i k)).val (central (H k)).val /
          dist c (central (H k)).val) atTop (𝓝 0)) ∧
        (∀ i : Fin (d + 1), Tendsto (fun k => dist c (central (U i k)).val) atTop
          (𝓝 (Metric.infDist c Mᶜ))) by
      obtain ⟨_, _, H, U, _, _, _, _, h1, h2, h3, h4, h5, h6, h7⟩ := h_ind d
      exact ⟨H, U, h1, h2, h3, h4, h5, h6, h7⟩
    intro d
    induction d with
    | zero =>
      obtain ⟨A, B, hA, hB, n, z, H, G, hspec⟩ := hdrop
      have hz : Tendsto z atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) inv_succ_tendsto_zero)
      have hpos_distH : ∀ k, 0 < dist c (central (H k)).val := fun k => by
        rw [(hspec k).2.2.2.2.1.dist_eq]
        exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
      have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
        have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
          (Eventually.of_forall fun k =>
            ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩) hz
        simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
      have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
        have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
          funext fun k => (hspec k).2.2.2.2.1.dist_eq
        simpa [heq] using hreach
      have hratG : Tendsto (fun k => dist (central (G k)).val (central (H k)).val /
          dist c (central (H k)).val) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_)
          inv_succ_tendsto_zero
        rw [div_le_iff₀ (hpos_distH k)]
        exact (hspec k).2.2.2.2.2.2.2.2.2.2.le
      have hdistGH : Tendsto (fun k => dist (central (G k)).val (central (H k)).val) atTop (𝓝 0) := by
        have hmul := hratG.mul hdistH
        rw [zero_mul] at hmul
        exact hmul.congr fun k => div_mul_cancel₀ _ (hpos_distH k).ne'
      have hdistG : Tendsto (fun k => dist c (central (G k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
        have h1 := hdistH.sub hdistGH; rw [sub_zero] at h1
        have h2 := hdistH.add hdistGH; rw [add_zero] at h2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
        · have htr := dist_triangle c (central (G k)).val (central (H k)).val; linarith
        · have htr := dist_triangle c (central (H k)).val (central (G k)).val
          rw [dist_comm (central (H k)).val (central (G k)).val] at htr; linarith
      have hG_per : Tendsto (fun k => period (G k)) atTop atTop :=
        tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.1.le) tendsto_id
      have hG_sc : Tendsto (fun k => score c (G k)) atTop atTop :=
        tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
      obtain ⟨hG_jac, _⟩ := jac_atTop_of_score_and_dist_le hG_sc hdistG
      refine ⟨n, z, H, fun _ => G,
        fun k => Nat.zero_lt_of_lt (hspec k).1, hz,
        fun k => (hspec k).2.2.1.1, fun k => (hspec k).2.2.2.2.1,
        fun i => Fin.elim0 i,
        fun _ k => (hspec k).2.2.2.2.2.2.2.2.2.1,
        fun _ => hG_per, fun _ => hG_sc, fun _ => hG_jac, fun _ => hratG, fun _ => hdistG⟩
    | succ d ih =>
      obtain ⟨n, z, H, U, hn, hz, hzero, hstop, hdesc, hgap, hper, hsc, hjac, hrat, hdist⟩ := ih
      have hstep := dropTwin_fixed_scale_peer_or_strict_cascade_step hinf hna hn hz hzero hstop
        (hgap (Fin.last d)) (hsc (Fin.last d)) (hrat (Fin.last d)) (hdist (Fin.last d))
      rcases hstep with hP | ⟨φ, U', hφ_mono, hlt_last, hgap', hper', hsc', hjac', hrat', hdist'⟩
      · exact (hpeer hP).elim
      let Unew : Fin (d + 2) → ℕ → ↑components :=
        Fin.snoc (fun i k => U i (φ k)) U'
      have hφ_ge : ∀ k, k ≤ φ k := hφ_mono.id_le
      refine ⟨n ∘ φ, z ∘ φ, H ∘ φ, Unew,
        fun k => hn (φ k),
        hz.comp hφ_mono.tendsto_atTop,
        fun k => hzero (φ k),
        fun k => hstop (φ k),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i k
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact hlt_last k
        · intro j
          simp only [Unew, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hdesc j (φ k)
      · intro i k
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.snoc_last]
          exact hgap' k
        · intro j
          simp only [Unew, Fin.snoc_castSucc, Function.comp_apply]
          have h1 := hgap j (φ k)
          have h2 := hφ_ge k
          omega
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.snoc_last]; exact hper'
        · intro j
          simp only [Unew, Fin.snoc_castSucc]
          exact (hper j).comp hφ_mono.tendsto_atTop
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.snoc_last]; exact hsc'
        · intro j
          simp only [Unew, Fin.snoc_castSucc]
          exact (hsc j).comp hφ_mono.tendsto_atTop
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.snoc_last]; exact hjac'
        · intro j
          simp only [Unew, Fin.snoc_castSucc]
          exact (hjac j).comp hφ_mono.tendsto_atTop
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.snoc_last]; exact hrat'
        · intro j
          simp only [Unew, Fin.snoc_castSucc]
          exact (hrat j).comp hφ_mono.tendsto_atTop
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Unew, Fin.snoc_last]; exact hdist'
        · intro j
          simp only [Unew, Fin.snoc_castSucc]
          exact (hdist j).comp hφ_mono.tendsto_atTop

/-- Original Theorem 5 (Unified `HasFixedScalePeer ∨ DeepDropCascade` dichotomy across ALL of `PersistentPairs`
and corresponding measure-zero reduction for `InfiniteReturns`):
1. Every `c` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c` satisfies
   `HasFixedScalePeer c ∨ DeepDropCascade c`.
2. `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` holds if and only if
   `HasFixedScalePeer` and `DeepDropCascade` both have measure zero on
   `InfiniteReturns ∩ remainingBoundary` and `InfiniteReturns ∩ Periods.hidden`. -/
public theorem persistentPairs_unified_fixed_scale_peer_or_deep_cascade :
    (∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨ DeepDropCascade c) ∧
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DeepDropCascade c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DeepDropCascade c} = 0) := by
  have hfs_peer : ∀ {c : ℂ}, InfiniteReturns c → FixedScaleDoublingTwin c → HasFixedScalePeer c := by
    intro c hinf hfs
    obtain ⟨H, D, r, hwin, hrjac, hD_dbl, htwo, hjac_cmp, _, _, hdistD⟩ :=
      fixedScaleDoublingTwin_exact_two_sided_microscopic_satellite_lock hinf hfs
    obtain ⟨H', _, r', _, hwin', hrjac', harea1, harea2, harea3, hatom, hrad, _⟩ :=
      fixedScaleDoublingTwin_zero_offset_window_and_cardioid_radial_lock hinf hfs
    -- Even cleaner: build directly from fixedScaleDoublingTwin_zero_offset_window_and_cardioid_radial_lock
    -- by taking the FixedScaleDoublingTwin witness H directly!
    obtain ⟨_, _, ε₀, N₀, _, _, hε₀, n, z, H₀, _, hspec⟩ := hfs
    have hz : Tendsto z atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun k => norm_nonneg (z k)) (fun k => (hspec k).2.1.le) inv_succ_tendsto_zero)
    have hzero : ∀ k, (quad c)^[n k] (z k) = 0 := fun k => (hspec k).2.2.1.1
    have hstop : ∀ k, Stops c (z k) (n k) (H₀ k) := fun k => (hspec k).2.2.2.2.1
    have hsc : Tendsto (fun k => score c (H₀ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hspec k).2.2.2.2.2.2.1.le) tendsto_natCast_atTop_atTop
    have hcl : ∀ k, clear (central (H₀ k)).val (ε₀ * dist c (central (H₀ k)).val)
        (period (H₀ k) - 1 - N₀) :=
      fun k => (hspec k).2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨r₀, hwin₀, hrjac₀⟩ :=
      clearDisk_fixed_scale_diverging_shape_window hinf hε₀ N₀ hz hzero hstop hsc hcl
    obtain ⟨h1, h2, h3⟩ :=
      clearDisk_fixed_scale_cardioid_area_and_ratio hinf hε₀ N₀ hz hzero hstop hsc hcl
    obtain ⟨ha, hr⟩ :=
      clearDisk_fixed_scale_uniform_radial_atoms hinf hε₀ N₀ hz hzero hstop hsc hcl
    have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
        (Eventually.of_forall fun k =>
          ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, hzero k⟩) hz
      simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
    have hdistH₀ : Tendsto (fun k => dist c (central (H₀ k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
      have heq : (fun k => dist c (central (H₀ k)).val) = (fun k => reach c (z k) (n k)) :=
        funext fun k => (hstop k).dist_eq
      simpa [heq] using hreach
    choose D₀ hD₀_per hD₀_dist using fun k => Double.witness (H₀ k)
    have hlarge : ∀ᶠ k in atTop, Double.cost + 1 < 8 * (r₀ k * jac (H₀ k)) :=
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) hrjac₀).eventually
        (eventually_gt_atTop (Double.cost + 1))
    have hD₀_pack : ∀ᶠ k in atTop,
        period (D₀ k) = 2 * period (H₀ k) ∧
        1 / 4 ≤ dist (central (D₀ k)).val (central (H₀ k)).val * jac (H₀ k) ∧
        dist (central (D₀ k)).val (central (H₀ k)).val * jac (H₀ k) < Double.cost + 1 ∧
        jac (H₀ k) < 4 * (Double.cost + 1) * jac (D₀ k) := by
      filter_upwards [hwin₀, hlarge] with k hwk hlg
      have hjacU : 0 < jac (H₀ k) := jac_pos (H₀ k)
      have hin : (central (D₀ k)).val ∈ ball (central (H₀ k)).val (8 * r₀ k) := by
        rw [Metric.mem_ball]
        have hlt : dist (central (D₀ k)).val (central (H₀ k)).val * jac (H₀ k) <
            (8 * r₀ k) * jac (H₀ k) := by linarith [hD₀_dist k]
        exact lt_of_mul_lt_mul_right hlt hjacU.le
      have hdbl : period (D₀ k) = 2 * period (H₀ k) := by
        rcases hD₀_per k with hlt | heq
        · exfalso
          have hcl0 : clear (central (H₀ k)).val (8 * r₀ k) (period (H₀ k) - 1 - 0) := by
            simpa [Nat.sub_zero] using hwk.free
          have hge := Ramified.smaller_dist_offset hcl0 (by omega : period (D₀ k) + 0 < period (H₀ k))
          exact (Metric.mem_ball.mp hin).not_ge hge
        · exact heq
      have hne : D₀ k ≠ H₀ k := by intro hs; rw [hs] at hdbl; have := period_pos (H₀ k); omega
      have hsep := distinct_components_center_separation hne
      have hjacD : 0 < jac (D₀ k) := jac_pos (D₀ k)
      have hjac_cmp : jac (H₀ k) < 4 * (Double.cost + 1) * jac (D₀ k) := by
        have hlo : 1 / (4 * jac (D₀ k)) ≤ dist (central (D₀ k)).val (central (H₀ k)).val := by
          have : 0 < 1 / (4 * jac (H₀ k)) := div_pos one_pos (by linarith)
          linarith [hsep.1]
        have hhi : dist (central (D₀ k)).val (central (H₀ k)).val < (Double.cost + 1) / jac (H₀ k) :=
          (lt_div_iff₀ hjacU).mpr (hD₀_dist k)
        have h1 : 1 / (4 * jac (D₀ k)) < (Double.cost + 1) / jac (H₀ k) := lt_of_le_of_lt hlo hhi
        rw [div_lt_div_iff₀ (by positivity) hjacU] at h1
        linarith
      exact ⟨hdbl, hsep.2, hD₀_dist k, hjac_cmp⟩
    exact ⟨H₀, D₀, r₀, hwin₀, hrjac₀, h1, h2, h3, ha, hr, hD₀_pack, hdistH₀⟩
  have hpoint : ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨ DeepDropCascade c := by
    intro c hinf hna hpp
    rcases nonAmple_persistentPairs_fixedScaleDoubling_or_dropTwin hinf hna hpp with hfs | hdrop
    · exact Or.inl (hfs_peer hinf hfs)
    · exact dropTwin_fixed_scale_peer_or_arbitrary_depth_cascade hinf hna hdrop
  refine ⟨hpoint, ?_⟩
  constructor
  · intro hzero
    exact ⟨measure_mono_null (fun c h => h.1) hzero,
      measure_mono_null (fun c h => h.1) hzero,
      measure_mono_null (fun c h => h.1) hzero,
      measure_mono_null (fun c h => h.1) hzero⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [infiniteReturns_null_iff_fixedScaleDoubling_and_dropTwin_null]
    have hamp : volume {c : ℂ | Renorm.InfiniteReturns c ∧ Ample c} = 0 :=
      measure_mono_null (fun c ⟨_, ha⟩ => ha) Renorm.Landing.all_ample_null
    have hsub1 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ FixedScaleDoublingTwin c} ⊆
        {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} :=
      fun c ⟨hinf, hrem, hfs⟩ => ⟨hinf, hrem, hfs_peer hinf hfs⟩
    have hsub3 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ FixedScaleDoublingTwin c} ⊆
        {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} :=
      fun c ⟨hinf, hh, hfs⟩ => ⟨hinf, hh, hfs_peer hinf hfs⟩
    have hsub2 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DropTwin c} ⊆
        ({c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ DeepDropCascade c}) ∪
        {c : ℂ | Renorm.InfiniteReturns c ∧ Ample c} := by
      intro c ⟨hinf, hrem, hdrop⟩
      by_cases ha : Ample c
      · exact Or.inr ⟨hinf, ha⟩
      · left
        rcases dropTwin_fixed_scale_peer_or_arbitrary_depth_cascade hinf ha hdrop with hp | hd
        · exact Or.inl ⟨hinf, hrem, hp⟩
        · exact Or.inr ⟨hinf, hrem, hd⟩
    have hsub4 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DropTwin c} ⊆
        ({c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ DeepDropCascade c}) ∪
        {c : ℂ | Renorm.InfiniteReturns c ∧ Ample c} := by
      intro c ⟨hinf, hh, hdrop⟩
      by_cases ha : Ample c
      · exact Or.inr ⟨hinf, ha⟩
      · left
        rcases dropTwin_fixed_scale_peer_or_arbitrary_depth_cascade hinf ha hdrop with hp | hd
        · exact Or.inl ⟨hinf, hh, hp⟩
        · exact Or.inr ⟨hinf, hh, hd⟩
    exact ⟨measure_mono_null hsub1 h1,
      measure_mono_null hsub2 (measure_union_null (measure_union_null h1 h2) hamp),
      measure_mono_null hsub3 h3,
      measure_mono_null hsub4 (measure_union_null (measure_union_null h3 h4) hamp)⟩

end

end MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
