module

public import MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 128: Uniform Microscopic Predecessor Law, Confined Koebe-Disk Cascades, and Satellite Rigidity

Pass 127 (`QuadTransferDropTwinMinimalDescentBridge.lean`) reduced
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` unconditionally to the 4 cells
`{remainingBoundary, Periods.hidden} × {HasFixedScalePeer, DeepDropCascade}`.

Pass 128 attacks **both** regimes directly with 5 original, unconditional theorems:

1. **`microscopic_clearance_peer_package`** (Sharp Microscopic Peer Extraction):
   Removes Pass 125–127's macroscopic fixed-scale requirement `ε₀ * dist(c, U_k)` completely:
   ANY sequence `U : ℕ → ↑components` with `score c (U k) → ∞`,
   `dist c (central (U k)) → infDist c Mᶜ`, and ANY (possibly microscopic!) radius sequence
   `R : ℕ → ℝ` with `clear (central (U k)) (R k) (period (U k) - 1)` and `R k * jac (U k) → ∞`
   unconditionally yields `HasFixedScalePeer c`.

2. **`not_hasFixedScalePeer_uniform_microscopic_predecessor`** (Global Uniform Predecessor Law):
   On `¬HasFixedScalePeer c` (for ANY `c : ℂ`, without needing `Low`, `piece`, or `DropTwin`),
   there exist single uniform constants `C₀ ≥ 1`, `S₀ ≥ 1`, `δ₀ > 0` depending only on `c` such
   that EVERY hyperbolic component `U` with `S₀ ≤ score c U` and
   `|dist c (central U) - infDist c Mᶜ| < δ₀` admits a strictly shorter-period neighbor `V`
   (`period V < period U`) with exact two-sided microscopic lock
   `1/4 ≤ dist(V, U) * jac U ≤ C₀` and uniform Jacobian inheritance `jac U < 4 * C₀ * jac V`.

3. **`not_hasFixedScalePeer_uniform_microscopic_cascade`** (Confined Geometric Koebe-Disk Cascade):
   For ANY `c` with `¬HasFixedScalePeer c` and ANY high-score sequence `H k` converging to
   `infDist c Mᶜ`, for EVERY depth `d : ℕ` and all sufficiently large `k`, inductive application
   of Theorem 2 produces `d + 1` pairwise distinct components `U : Fin (d + 1) → ↑components`
   with `U 0 = H k`, strictly descending periods, uniform `[1/4, C₀]` microscopic step locks,
   explicit geometric Jacobian floor `jac (H k) ≤ (4 * C₀)^i * jac (U i)`,
   explicit microscopic confinement `dist(U i, H k) ≤ (4 * C₀)^i / jac (H k)`, and
   `d + 1` **pairwise disjoint** open Koebe disks `ball (central (U i)) (1 / (4 * jac (U i))) ⊆ (U i).val`
   all contained inside the single microscopic ball `ball (central (H k)) (2 * (4 * C₀)^d / jac (H k))`.

4. **`hasFixedScalePeer_double_satellite_rigidity`** (Front B: Doubling Satellite Rigidity):
   On `HasFixedScalePeer c`, the microscopic period-doubling satellites `D k` unconditionally
   satisfy `score c (U k) → ∞`, `jac (U k) → ∞`, `jac (D k) → ∞`, `score c (D k) → ∞`,
   `dist(D k, U k) / dist(c, U k) → 0`, `dist(c, D k) / dist(c, U k) → 1`,
   `dist(c, D k) → infDist c Mᶜ`, pairwise disjoint Koebe disks for `U k` and `D k`, AND
   inherited zero-free clearance `clear (central (D k)) (4 * r k) (period (U k) - 1)` with
   `4 * r k * jac (U k) → ∞` (so `central (U k)` is the unique zero of `critical (period (U k) - 1)`
   in `ball (central (D k)) (4 * r k)`).

5. **`persistentPairs_uniform_microscopic_cascade_dichotomy`**:
   Sharpens Pass 127's 4-cell reduction unconditionally from macroscopic `DeepDropCascade` to
   `UniformMicroscopicCascade`:
   - Every `c` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c` satisfies
     `HasFixedScalePeer c ∨ UniformMicroscopicCascade c`.
   - `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` iff `HasFixedScalePeer` and
     `UniformMicroscopicCascade` both have measure zero on `InfiniteReturns ∩ remainingBoundary`
     and `InfiniteReturns ∩ Periods.hidden`.
-/

namespace MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge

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
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge

/-- Uniform microscopic period-drop cascade with confined pairwise-disjoint Koebe disks at every
depth `d : ℕ`: a single uniform constant `C₀ ≥ 1` and a high-score sequence `H k` converging to
`infDist c Mᶜ` such that for every `d : ℕ` and all large `k`, `d + 1` pairwise distinct components
`U 0 = H k, U 1, ..., U d` descend strictly in period with `[1/4, C₀]` microscopic step locks,
`(4 * C₀)^i` geometric Jacobian floor, and pairwise-disjoint Koebe disks all inside
`ball (central (H k)) (2 * (4 * C₀)^d / jac (H k))`. -/
@[expose] public def UniformMicroscopicCascade (c : ℂ) : Prop :=
  DeepDropCascade c ∧
  ∃ (C₀ : ℝ) (H : ℕ → ↑components),
    1 ≤ C₀ ∧
    Tendsto (fun k => score c (H k)) atTop atTop ∧
    Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
    ∀ d : ℕ, ∀ᶠ k in atTop,
      ∃ U : Fin (d + 1) → ↑components,
        U 0 = H k ∧
        (∀ i : Fin d, period (U i.succ) < period (U i.castSucc)) ∧
        (∀ i : Fin d,
          1 / 4 ≤ dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ∧
          dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ≤ C₀) ∧
        (∀ i : Fin (d + 1), jac (H k) ≤ (4 * C₀) ^ (i : ℕ) * jac (U i)) ∧
        (∀ i : Fin (d + 1),
          dist (central (U i)).val (central (H k)).val ≤ (4 * C₀) ^ (i : ℕ) / jac (H k)) ∧
        (∀ i j : Fin (d + 1), i ≠ j →
          Disjoint (ball (central (U i)).val (1 / (4 * jac (U i))))
            (ball (central (U j)).val (1 / (4 * jac (U j))))) ∧
        (∀ i : Fin (d + 1),
          ball (central (U i)).val (1 / (4 * jac (U i))) ⊆
            ball (central (H k)).val (2 * (4 * C₀) ^ d / jac (H k)))

private lemma dist_mul_jac_atTop_of_score {c : ℂ} {U : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop) :
    Tendsto (fun k => dist c (central (U k)).val * jac (U k)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hsc ⊢
  intro b
  obtain ⟨N, hN⟩ := hsc ((max b 0) ^ 2)
  refine ⟨N, fun k hk => ?_⟩
  have h1 : (max b 0) ^ 2 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2 := hN k hk
  have hnonneg : 0 ≤ dist c (central (U k)).val * jac (U k) :=
    mul_nonneg dist_nonneg (jac_pos (U k)).le
  have hmax : max b 0 ≤ dist c (central (U k)).val * jac (U k) := by
    nlinarith [le_max_right b 0]
  exact (le_max_left b 0).trans hmax

private lemma jac_atTop_of_score_and_dist {c : ℂ} {U : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop)
    (hdist : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))) :
    Tendsto (fun k => jac (U k)) atTop atTop := by
  have hdj := dist_mul_jac_atTop_of_score hsc
  have hbd : ∀ᶠ k in atTop, dist c (central (U k)).val ≤ Metric.infDist c Mᶜ + 1 :=
    hdist.eventually (ge_mem_nhds (by linarith))
  have hC : 0 < Metric.infDist c Mᶜ + 1 := by linarith [Metric.infDist_nonneg (x := c) (s := Mᶜ)]
  rw [tendsto_atTop_atTop]
  intro b
  have hmul := (hdj.eventually (eventually_ge_atTop (b * (Metric.infDist c Mᶜ + 1)))).and hbd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmul
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  have h3 : dist c (central (U k)).val * jac (U k) ≤ (Metric.infDist c Mᶜ + 1) * jac (U k) :=
    mul_le_mul_of_nonneg_right h2 (jac_pos (U k)).le
  nlinarith

/-- Original Theorem 1 (Sharp Microscopic Clearance Peer Extraction):
ANY component sequence `U : ℕ → ↑components` with `score c (U k) → ∞`,
`dist c (central (U k)) → infDist c Mᶜ`, and ANY radius sequence `R : ℕ → ℝ` (possibly
microscopic!) satisfying `clear (central (U k)) (R k) (period (U k) - 1)` and
`R k * jac (U k) → ∞` unconditionally yields `HasFixedScalePeer c`. -/
public theorem microscopic_clearance_peer_package
    {c : ℂ} {U : ℕ → ↑components} {R : ℕ → ℝ}
    (hsc : Tendsto (fun k => score c (U k)) atTop atTop)
    (hdist : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)))
    (hcl : ∀ᶠ k in atTop, clear (central (U k)).val (R k) (period (U k) - 1))
    (hrad_jac : Tendsto (fun k => R k * jac (U k)) atTop atTop) :
    HasFixedScalePeer c := by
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

/-- Original Theorem 2 (Global Uniform Microscopic Predecessor Law on `¬HasFixedScalePeer c`):
For ANY `c : ℂ` with `¬HasFixedScalePeer c`, there exist single uniform constants
`C₀ ≥ 1`, `S₀ ≥ 1`, `δ₀ > 0` such that EVERY hyperbolic component `U` with `S₀ ≤ score c U`
and `|dist c (central U) - infDist c Mᶜ| < δ₀` admits a strictly shorter-period neighbor `V`
(`period V < period U`) with exact two-sided microscopic lock
`1 / 4 ≤ dist (central V) (central U) * jac U ≤ C₀` and `jac U < 4 * C₀ * jac V`. -/
public theorem not_hasFixedScalePeer_uniform_microscopic_predecessor
    {c : ℂ} (hno : ¬HasFixedScalePeer c) :
    ∃ (C₀ S₀ δ₀ : ℝ), 1 ≤ C₀ ∧ 1 ≤ S₀ ∧ 0 < δ₀ ∧
      ∀ U : ↑components,
        S₀ ≤ score c U →
        |dist c (central U).val - Metric.infDist c Mᶜ| < δ₀ →
        ∃ V : ↑components,
          period V < period U ∧
          1 / 4 ≤ dist (central V).val (central U).val * jac U ∧
          dist (central V).val (central U).val * jac U ≤ C₀ ∧
          jac U < 4 * C₀ * jac V := by
  by_contra h
  push Not at h
  have hseq : ∀ k : ℕ, ∃ U : ↑components,
      ((k : ℝ) + 1) ≤ score c U ∧
      |dist c (central U).val - Metric.infDist c Mᶜ| < ((k : ℝ) + 1)⁻¹ ∧
      ∀ V : ↑components, period V < period U →
        ((k : ℝ) + 1) < dist (central V).val (central U).val * jac U := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨U, hscU, hdistU, hfail⟩ := h ((k : ℝ) + 1) ((k : ℝ) + 1) ((k : ℝ) + 1)⁻¹ hk1 hk1 hinv_pos
    refine ⟨U, hscU, hdistU, fun V hper => ?_⟩
    by_contra hle
    push Not at hle
    have hne : V ≠ U := fun heq => by rw [heq] at hper; omega
    have hsep := distinct_components_center_separation hne
    have hjacU : 0 < jac U := jac_pos U
    have hjacV : 0 < jac V := jac_pos V
    have hjac_cmp : jac U < 4 * ((k : ℝ) + 1) * jac V := by
      have hlo : 1 / (4 * jac V) < dist (central V).val (central U).val := by
        have : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith)
        linarith [hsep.1]
      have hhi : dist (central V).val (central U).val ≤ ((k : ℝ) + 1) / jac U :=
        (le_div_iff₀ hjacU).mpr hle
      have h1 : 1 / (4 * jac V) < ((k : ℝ) + 1) / jac U := lt_of_lt_of_le hlo hhi
      rw [div_lt_div_iff₀ (by positivity) hjacU] at h1
      linarith
    exact (hfail V hper hsep.2 hle).not_gt hjac_cmp
  choose U hU_sc hU_dist hU_far using hseq
  let R : ℕ → ℝ := fun k => ((k : ℝ) + 1) / jac (U k)
  have hsc_top : Tendsto (fun k => score c (U k)) atTop atTop :=
    tendsto_atTop_mono hU_sc (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdist_lim : Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hinv) ε hε
    refine ⟨N, fun k hk => ?_⟩
    have h1 : ((k : ℝ) + 1)⁻¹ < ε := by
      have := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (by positivity))] at this
      exact this
    rw [Real.dist_eq]
    exact (hU_dist k).trans h1
  have hcl : ∀ᶠ k in atTop, clear (central (U k)).val (R k) (period (U k) - 1) := by
    refine Eventually.of_forall fun k x hx i hi hcrit => ?_
    obtain ⟨V, rfl, hdvd⟩ := LocalSize.hit hcrit
    have hVle : period V ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvd
    have hVlt : period V < period (U k) := by omega
    have hfar := hU_far k V hVlt
    have hmem : dist (central V).val (central (U k)).val < ((k : ℝ) + 1) / jac (U k) :=
      Metric.mem_ball.mp hx
    have hlt := (lt_div_iff₀ (jac_pos (U k))).mp hmem
    linarith
  have hrad_jac : Tendsto (fun k => R k * jac (U k)) atTop atTop := by
    have hcongr : (fun k : ℕ => R k * jac (U k)) = (fun k : ℕ => (k : ℝ) + 1) := by
      funext k
      dsimp only [R]
      exact div_mul_cancel₀ _ (jac_pos (U k)).ne'
    rw [hcongr]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact hno (microscopic_clearance_peer_package hsc_top hdist_lim hcl hrad_jac)

/-- Original Theorem 3 (Arbitrarily Deep Uniform Microscopic Cascade & Confined Disjoint Koebe Disks):
If `¬HasFixedScalePeer c` and `H : ℕ → ↑components` is ANY high-score sequence converging to
`infDist c Mᶜ`, then there exists a SINGLE uniform constant `C₀ ≥ 1` such that for EVERY depth
`d : ℕ` and all sufficiently large `k`, there exist `d + 1` pairwise distinct components
`U : Fin (d + 1) → ↑components` with `U 0 = H k`, strict period descent, `[1/4, C₀]` microscopic
step locks, geometric Jacobian floor `jac (H k) ≤ (4 * C₀)^i * jac (U i)`, microscopic confinement
`dist(U i, H k) ≤ (4 * C₀)^i / jac (H k)`, and `d + 1` pairwise disjoint open Koebe disks
`ball (central (U i)) (1 / (4 * jac (U i))) ⊆ ball (central (H k)) (2 * (4 * C₀)^d / jac (H k))`. -/
public theorem not_hasFixedScalePeer_uniform_microscopic_cascade
    {c : ℂ} (hno : ¬HasFixedScalePeer c)
    {H : ℕ → ↑components}
    (hsc : Tendsto (fun k => score c (H k)) atTop atTop)
    (hdist : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ d : ℕ, ∀ᶠ k in atTop,
        ∃ U : Fin (d + 1) → ↑components,
          U 0 = H k ∧
          (∀ i : Fin d, period (U i.succ) < period (U i.castSucc)) ∧
          (∀ i : Fin d,
            1 / 4 ≤ dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ∧
            dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ≤ C₀) ∧
          (∀ i : Fin (d + 1), jac (H k) ≤ (4 * C₀) ^ (i : ℕ) * jac (U i)) ∧
          (∀ i : Fin (d + 1),
            dist (central (U i)).val (central (H k)).val ≤ (4 * C₀) ^ (i : ℕ) / jac (H k)) ∧
          (∀ i j : Fin (d + 1), i ≠ j →
            Disjoint (ball (central (U i)).val (1 / (4 * jac (U i))))
              (ball (central (U j)).val (1 / (4 * jac (U j))))) ∧
          (∀ i : Fin (d + 1),
            ball (central (U i)).val (1 / (4 * jac (U i))) ⊆
              ball (central (H k)).val (2 * (4 * C₀) ^ d / jac (H k))) := by
  obtain ⟨C₀, S₀, δ₀, hC₀, hS₀, hδ₀, hstep⟩ :=
    not_hasFixedScalePeer_uniform_microscopic_predecessor hno
  refine ⟨C₀, hC₀, fun d => ?_⟩
  have hjac_top := jac_atTop_of_score_and_dist hsc hdist
  have hdj_top := dist_mul_jac_atTop_of_score hsc
  have hclose : ∀ᶠ k in atTop, |dist c (central (H k)).val - Metric.infDist c Mᶜ| < δ₀ / 2 := by
    have := (Metric.tendsto_atTop.mp hdist) (δ₀ / 2) (half_pos hδ₀)
    obtain ⟨N, hN⟩ := this
    exact eventually_atTop.mpr ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
  have hshift : ∀ᶠ k in atTop, (4 * C₀) ^ d / jac (H k) < δ₀ / 2 := by
    have h4C : 0 < (4 * C₀) ^ d := by positivity
    filter_upwards [hjac_top.eventually (eventually_gt_atTop ((4 * C₀) ^ d / (δ₀ / 2)))] with k hk
    rw [div_lt_iff₀ (jac_pos (H k))]
    have h1 := (div_lt_iff₀ (half_pos hδ₀)).mp hk
    linarith
  have hbig_dj : ∀ᶠ k in atTop,
      2 * (4 * C₀) ^ d * (S₀ + 1) ≤ dist c (central (H k)).val * jac (H k) :=
    hdj_top.eventually (eventually_ge_atTop (2 * (4 * C₀) ^ d * (S₀ + 1)))
  filter_upwards [hclose, hshift, hbig_dj] with k hk_close hk_shift hk_dj
  have hbuild : ∀ m : ℕ, m ≤ d →
      ∃ U : Fin (m + 1) → ↑components,
        U 0 = H k ∧
        (∀ i : Fin m, period (U i.succ) < period (U i.castSucc)) ∧
        (∀ i : Fin m,
          1 / 4 ≤ dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ∧
          dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ≤ C₀) ∧
        (∀ i : Fin (m + 1), jac (H k) ≤ (4 * C₀) ^ (i : ℕ) * jac (U i)) ∧
        (∀ i : Fin (m + 1),
          dist (central (U i)).val (central (H k)).val ≤ (4 * C₀) ^ (i : ℕ) / jac (H k)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => H k, rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i; fin_cases i; simp
      · intro i; fin_cases i; simp [(jac_pos (H k)).le]
    | succ m ih =>
      obtain ⟨U, hU0, hUper, hUlock, hUjac, hUconf⟩ := ih (Nat.le_of_succ_le hm)
      let last : Fin (m + 1) := Fin.last m
      have hjacH : 0 < jac (H k) := jac_pos (H k)
      have h4C_ge1 : (1 : ℝ) ≤ 4 * C₀ := by linarith
      have hpow_le : (4 * C₀) ^ m ≤ (4 * C₀) ^ d :=
        pow_le_pow_right₀ h4C_ge1 (Nat.le_of_succ_le hm)
      have hlast_conf : dist (central (U last)).val (central (H k)).val ≤ (4 * C₀) ^ m / jac (H k) :=
        hUconf last
      have hlast_dist : |dist c (central (U last)).val - Metric.infDist c Mᶜ| < δ₀ := by
        have htri : |dist c (central (U last)).val - dist c (central (H k)).val| ≤
            dist (central (U last)).val (central (H k)).val := by
          rw [abs_sub_le_iff]
          constructor
          · have := dist_triangle c (central (H k)).val (central (U last)).val
            rw [dist_comm (central (H k)).val (central (U last)).val] at this
            linarith
          · have := dist_triangle c (central (U last)).val (central (H k)).val
            linarith
        have h1 : dist (central (U last)).val (central (H k)).val < δ₀ / 2 := by
          calc dist (central (U last)).val (central (H k)).val
              ≤ (4 * C₀) ^ m / jac (H k) := hlast_conf
            _ ≤ (4 * C₀) ^ d / jac (H k) := div_le_div_of_nonneg_right hpow_le hjacH.le
            _ < δ₀ / 2 := hk_shift
        have h2 := abs_sub_le (dist c (central (U last)).val) (dist c (central (H k)).val)
          (Metric.infDist c Mᶜ)
        linarith
      have hlast_sc : S₀ ≤ score c (U last) := by
        have hdj_last : S₀ ≤ dist c (central (U last)).val * jac (U last) := by
          have htri := dist_triangle c (central (U last)).val (central (H k)).val
          have hdist_lo : dist c (central (H k)).val - (4 * C₀) ^ m / jac (H k) ≤
              dist c (central (U last)).val := by linarith [hlast_conf]
          have hmul_lo : (dist c (central (H k)).val * jac (H k) - (4 * C₀) ^ m) ≤
              dist c (central (U last)).val * jac (H k) := by
            have := mul_le_mul_of_nonneg_right hdist_lo hjacH.le
            have hsimp : (dist c (central (H k)).val - (4 * C₀) ^ m / jac (H k)) * jac (H k) =
                dist c (central (H k)).val * jac (H k) - (4 * C₀) ^ m := by
              field_simp [hjacH.ne']
            linarith
          have hstep1 : (4 * C₀) ^ d * S₀ ≤ dist c (central (U last)).val * jac (H k) := by
            have h4C_pos : 0 < (4 * C₀) ^ d := by positivity
            nlinarith
          have hstep2 : dist c (central (U last)).val * jac (H k) ≤
              (4 * C₀) ^ d * (dist c (central (U last)).val * jac (U last)) := by
            have hjac_last : jac (H k) ≤ (4 * C₀) ^ d * jac (U last) :=
              (hUjac last).trans (mul_le_mul_of_nonneg_right hpow_le (jac_pos (U last)).le)
            have hdn : 0 ≤ dist c (central (U last)).val := dist_nonneg
            have := mul_le_mul_of_nonneg_left hjac_last hdn
            linarith
          have h4C_pos : 0 < (4 * C₀) ^ d := by positivity
          nlinarith
        have hsc_eq : score c (U last) = (dist c (central (U last)).val * jac (U last)) ^ 2 := rfl
        rw [hsc_eq]
        nlinarith
      obtain ⟨V, hVper, hVlo, hVhi, hVjac⟩ := hstep (U last) hlast_sc hlast_dist
      let U' : Fin (m + 2) → ↑components := Fin.snoc U V
      refine ⟨U', ?_, ?_, ?_, ?_, ?_⟩
      · simp [U', hU0]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · show period (U' (Fin.last m).succ) < period (U' (Fin.last m).castSucc)
          dsimp only [U']
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact hVper
        · show period (U' j.castSucc.succ) < period (U' j.castSucc.castSucc)
          dsimp only [U']
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hUper j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · show 1 / 4 ≤ dist (central (U' (Fin.last m).succ)).val
              (central (U' (Fin.last m).castSucc)).val * jac (U' (Fin.last m).castSucc) ∧
            dist (central (U' (Fin.last m).succ)).val
              (central (U' (Fin.last m).castSucc)).val * jac (U' (Fin.last m).castSucc) ≤ C₀
          dsimp only [U']
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨hVlo, hVhi⟩
        · show 1 / 4 ≤ dist (central (U' j.castSucc.succ)).val
              (central (U' j.castSucc.castSucc)).val * jac (U' j.castSucc.castSucc) ∧
            dist (central (U' j.castSucc.succ)).val
              (central (U' j.castSucc.castSucc)).val * jac (U' j.castSucc.castSucc) ≤ C₀
          dsimp only [U']
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hUlock j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [U', Fin.snoc_last, Fin.val_last]
          have h1 : jac (H k) ≤ (4 * C₀) ^ m * jac (U last) := hUjac last
          have h2 : jac (U last) ≤ (4 * C₀) * jac V := hVjac.le
          have hpow_pos : 0 ≤ (4 * C₀) ^ m := by positivity
          calc jac (H k)
              ≤ (4 * C₀) ^ m * jac (U last) := h1
            _ ≤ (4 * C₀) ^ m * ((4 * C₀) * jac V) := mul_le_mul_of_nonneg_left h2 hpow_pos
            _ = (4 * C₀) ^ (m + 1) * jac V := by rw [pow_succ]; ring
        · simpa [U', Fin.snoc_castSucc] using hUjac j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [U', Fin.snoc_last, Fin.val_last]
          have htri := dist_triangle (central V).val (central (U last)).val (central (H k)).val
          have hstep_dist : dist (central V).val (central (U last)).val ≤
              C₀ * (4 * C₀) ^ m / jac (H k) := by
            have h1 : dist (central V).val (central (U last)).val ≤ C₀ / jac (U last) :=
              (le_div_iff₀ (jac_pos (U last))).mpr hVhi
            have h2 : (jac (U last))⁻¹ ≤ (4 * C₀) ^ m / jac (H k) := by
              rw [inv_eq_one_div, div_le_div_iff₀ (jac_pos (U last)) hjacH, one_mul]
              simpa [last] using hUjac last
            calc dist (central V).val (central (U last)).val
                ≤ C₀ * (jac (U last))⁻¹ := by rwa [div_eq_mul_inv] at h1
              _ ≤ C₀ * ((4 * C₀) ^ m / jac (H k)) := mul_le_mul_of_nonneg_left h2 (by linarith)
              _ = C₀ * (4 * C₀) ^ m / jac (H k) := by ring
          have hpow_pos : 0 ≤ (4 * C₀) ^ m := by positivity
          have hsum : (4 * C₀) ^ m / jac (H k) + C₀ * (4 * C₀) ^ m / jac (H k) ≤
              (4 * C₀) ^ (m + 1) / jac (H k) := by
            rw [← add_div, div_le_div_iff_of_pos_right hjacH, pow_succ]
            nlinarith
          linarith
        · simpa [U', Fin.snoc_castSucc] using hUconf j
  obtain ⟨U, hU0, hUper, hUlock, hUjac, hUconf⟩ := hbuild d le_rfl
  have hanti : StrictAnti (fun i : Fin (d + 1) => period (U i)) :=
    Fin.strictAnti_iff_succ_lt.mpr hUper
  have hdisj : ∀ i j : Fin (d + 1), i ≠ j →
      Disjoint (ball (central (U i)).val (1 / (4 * jac (U i))))
        (ball (central (U j)).val (1 / (4 * jac (U j)))) := by
    intro i j hij
    have hne : U i ≠ U j := by
      intro heq
      have hpeq : period (U i) = period (U j) := congrArg period heq
      exact hij (hanti.injective hpeq)
    have hcomp : Disjoint (U i).val (U j).val :=
      components_disjoint (U i).property (U j).property (fun e => hne (Subtype.ext e))
    exact hcomp.mono (center_estimate (U i)).1 (center_estimate (U j)).1
  have hball_sub : ∀ i : Fin (d + 1),
      ball (central (U i)).val (1 / (4 * jac (U i))) ⊆
        ball (central (H k)).val (2 * (4 * C₀) ^ d / jac (H k)) := by
    intro i z hz
    rw [Metric.mem_ball] at hz ⊢
    have htri := dist_triangle z (central (U i)).val (central (H k)).val
    have h4C_ge1 : (1 : ℝ) ≤ 4 * C₀ := by linarith
    have hpow_le : (4 * C₀) ^ (i : ℕ) ≤ (4 * C₀) ^ d :=
      pow_le_pow_right₀ h4C_ge1 (Nat.le_of_lt_succ i.isLt)
    have hjacH : 0 < jac (H k) := jac_pos (H k)
    have hjacUi : 0 < jac (U i) := jac_pos (U i)
    have hrad_le : 1 / (4 * jac (U i)) ≤ (4 * C₀) ^ d / jac (H k) := by
      rw [div_le_div_iff₀ (by linarith) hjacH]
      have h1 : jac (H k) ≤ (4 * C₀) ^ d * jac (U i) :=
        (hUjac i).trans (mul_le_mul_of_nonneg_right hpow_le hjacUi.le)
      have h2 : 0 ≤ (4 * C₀) ^ d * jac (U i) := mul_nonneg (by positivity) hjacUi.le
      linarith
    have hconf_le : dist (central (U i)).val (central (H k)).val ≤ (4 * C₀) ^ d / jac (H k) :=
      (hUconf i).trans (div_le_div_of_nonneg_right hpow_le hjacH.le)
    have h2eq : (4 * C₀) ^ d / jac (H k) + (4 * C₀) ^ d / jac (H k) =
        2 * (4 * C₀) ^ d / jac (H k) := by ring
    linarith
  exact ⟨U, hU0, hUper, hUlock, hUjac, hUconf, hdisj, hball_sub⟩

/-- Original Theorem 4 (Front B — Quantitative Satellite Rigidity on `HasFixedScalePeer c`):
On `HasFixedScalePeer c`, the microscopic period-doubling satellites `D k` unconditionally satisfy:
1. `score c (U k) → ∞`, `jac (U k) → ∞`, `jac (D k) → ∞`, and `score c (D k) → ∞`;
2. exact ratio collapse `dist(D k, U k) / dist(c, U k) → 0` and `dist(c, D k) / dist(c, U k) → 1`,
   and `dist(c, D k) → infDist c Mᶜ`;
3. pairwise disjoint Koebe disks for `U k` and `D k`;
4. inherited zero-free clearance `clear (central (D k)) (4 * r k) (period (U k) - 1)` with
   `4 * r k * jac (U k) → ∞`, and `central (U k)` is the unique zero of `critical (period (U k) - 1)`
   in `ball (central (D k)) (4 * r k)`. -/
public theorem hasFixedScalePeer_double_satellite_rigidity
    {c : ℂ} (hpeer : HasFixedScalePeer c) :
    ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
      Tendsto (fun k => score c (U k)) atTop atTop ∧
      Tendsto (fun k => jac (U k)) atTop atTop ∧
      Tendsto (fun k => jac (D k)) atTop atTop ∧
      Tendsto (fun k => score c (D k)) atTop atTop ∧
      Tendsto (fun k => dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (D k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) ∧
      Tendsto (fun k => dist c (central (D k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      (∀ᶠ k in atTop,
        Disjoint (ball (central (U k)).val (1 / (4 * jac (U k))))
          (ball (central (D k)).val (1 / (4 * jac (D k))))) ∧
      (∀ᶠ k in atTop,
        clear (central (D k)).val (4 * r k) (period (U k) - 1) ∧
        ∀ x ∈ ball (central (D k)).val (4 * r k),
          critical (period (U k) - 1) x = 0 → x = (central (U k)).val) ∧
      Tendsto (fun k => 4 * r k * jac (U k)) atTop atTop := by
  obtain ⟨U, D, r, hwin, hrjac, harea, hsc_vol, hvol_zero, _, _, hD_pack, hdistU⟩ := hpeer
  have hscU : Tendsto (fun k => score c (U k)) atTop atTop := by
    have hpos_scv : ∀ᶠ k in atTop, 1 ≤ score c (U k) * volume.real (U k).val /
        dist c (central (U k)).val ^ 2 :=
      hsc_vol.eventually (le_mem_nhds (show (1 : ℝ) < 3 * π / 2 by linarith [Real.two_le_pi]))
    have hnonneg_v : ∀ k, 0 ≤ volume.real (U k).val / dist c (central (U k)).val ^ 2 :=
      fun k => div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    rw [tendsto_atTop_atTop]
    intro b
    let ε : ℝ := (max b 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right b 1))
    have hv_small : ∀ᶠ k in atTop, volume.real (U k).val / dist c (central (U k)).val ^ 2 < ε := by
      have := (Metric.tendsto_atTop.mp hvol_zero) ε hε
      obtain ⟨N, hN⟩ := this
      refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg_v k)] at h1
      exact h1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpos_scv.and hv_small)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := hN k hk
    have hv_pos : 0 < volume.real (U k).val / dist c (central (U k)).val ^ 2 := by
      by_contra hle
      push Not at hle
      have hv0 : volume.real (U k).val / dist c (central (U k)).val ^ 2 = 0 :=
        le_antisymm hle (hnonneg_v k)
      have h0 : score c (U k) * volume.real (U k).val / dist c (central (U k)).val ^ 2 = 0 := by
        rw [mul_div_assoc, hv0, mul_zero]
      linarith
    have hsc_ge : max b 1 ≤ score c (U k) := by
      have hmul : score c (U k) * (volume.real (U k).val / dist c (central (U k)).val ^ 2) ≥ 1 := by
        simpa [mul_div_assoc] using h1
      have h3 : max b 1 * (volume.real (U k).val / dist c (central (U k)).val ^ 2) < 1 := by
        have hmb : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
        have := mul_lt_mul_of_pos_left h2 hmb
        rwa [mul_inv_cancel₀ hmb.ne'] at this
      nlinarith
    exact (le_max_left b 1).trans hsc_ge
  have hdjU := dist_mul_jac_atTop_of_score hscU
  have hjacU := jac_atTop_of_score_and_dist hscU hdistU
  have hCpos : 0 < 4 * (Double.cost + 1) := by linarith [Double.cost_pos]
  have hjacD : Tendsto (fun k => jac (D k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hjacU.eventually (eventually_ge_atTop (4 * (Double.cost + 1) * b))).and hD_pack)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨h1, _, _, _, hcmp⟩ := hN k hk
    nlinarith
  have hratio_zero : Tendsto (fun k => dist (central (D k)).val (central (U k)).val /
      dist c (central (U k)).val) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k => (Double.cost + 1) / (dist c (central (U k)).val * jac (U k)))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hdjU).const_mul (Double.cost + 1)
    refine squeeze_zero' (Eventually.of_forall fun k => div_nonneg dist_nonneg dist_nonneg) ?_ hupper
    filter_upwards [hD_pack, hdjU.eventually (eventually_gt_atTop 0)] with k hk hdj
    have hdist_pos : 0 < dist c (central (U k)).val :=
      pos_of_mul_pos_left hdj (jac_pos (U k)).le
    have hjac_pos : 0 < jac (U k) := jac_pos (U k)
    rw [div_le_div_iff₀ hdist_pos (mul_pos hdist_pos hjac_pos)]
    have h1 : dist (central (D k)).val (central (U k)).val * jac (U k) ≤ Double.cost + 1 := hk.2.2.1.le
    nlinarith
  have hratio_one : Tendsto (fun k => dist c (central (D k)).val /
      dist c (central (U k)).val) atTop (𝓝 1) := by
    have hlo : Tendsto (fun k => 1 - dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hratio_zero
    have hhi : Tendsto (fun k => 1 + dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hratio_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hdjU.eventually (eventually_gt_atTop 0)] with k hdj
      have hd : 0 < dist c (central (U k)).val := pos_of_mul_pos_left hdj (jac_pos (U k)).le
      have htri := dist_triangle c (central (D k)).val (central (U k)).val
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
      linarith
    · filter_upwards [hdjU.eventually (eventually_gt_atTop 0)] with k hdj
      have hd : 0 < dist c (central (U k)).val := pos_of_mul_pos_left hdj (jac_pos (U k)).le
      have htri := dist_triangle c (central (U k)).val (central (D k)).val
      rw [dist_comm (central (U k)).val (central (D k)).val] at htri
      rw [div_le_iff₀ hd]
      have hsimp : (1 + dist (central (D k)).val (central (U k)).val / dist c (central (U k)).val) *
          dist c (central (U k)).val =
          dist c (central (U k)).val + dist (central (D k)).val (central (U k)).val := by
        field_simp [hd.ne']
      linarith
  have hscD : Tendsto (fun k => score c (D k)) atTop atTop := by
    have hdjD : Tendsto (fun k => dist c (central (D k)).val * jac (D k)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      have hr_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ dist c (central (D k)).val /
          dist c (central (U k)).val :=
        hratio_one.eventually (le_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
      have hbig : ∀ᶠ k in atTop, 8 * (Double.cost + 1) * max b 0 ≤
          dist c (central (U k)).val * jac (U k) :=
        hdjU.eventually (eventually_ge_atTop (8 * (Double.cost + 1) * max b 0))
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hr_half.and (hbig.and (hD_pack.and (hdjU.eventually (eventually_gt_atTop 0)))))
      refine ⟨N, fun k hk => ?_⟩
      obtain ⟨hrh, hbg, ⟨_, _, _, hcmp⟩, hdj⟩ := hN k hk
      have hdU : 0 < dist c (central (U k)).val := pos_of_mul_pos_left hdj (jac_pos (U k)).le
      have hdist_lo : (1 / 2) * dist c (central (U k)).val ≤ dist c (central (D k)).val := by
        have := (le_div_iff₀ hdU).mp hrh; linarith
      have hjac_lo : jac (U k) / (4 * (Double.cost + 1)) ≤ jac (D k) :=
        (div_le_iff₀ hCpos).mpr (by linarith)
      have hprod : ((1 / 2) * dist c (central (U k)).val) * (jac (U k) / (4 * (Double.cost + 1))) ≤
          dist c (central (D k)).val * jac (D k) :=
        mul_le_mul hdist_lo hjac_lo (div_nonneg (jac_pos (U k)).le hCpos.le) dist_nonneg
      have hsimp : ((1 / 2) * dist c (central (U k)).val) * (jac (U k) / (4 * (Double.cost + 1))) =
          (dist c (central (U k)).val * jac (U k)) / (8 * (Double.cost + 1)) := by
        have h8 : (8 * (Double.cost + 1) : ℝ) ≠ 0 := by linarith [Double.cost_pos]
        field_simp [hCpos.ne', h8]
        ring
      rw [hsimp] at hprod
      have hmb : max b 0 ≤ (dist c (central (U k)).val * jac (U k)) / (8 * (Double.cost + 1)) :=
        (le_div_iff₀ (by linarith [Double.cost_pos])).mpr (by linarith)
      exact ((le_max_left b 0).trans hmb).trans hprod
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hdjD) (max b 1)
    refine ⟨N, fun k hk => ?_⟩
    have h1 : max b 1 ≤ dist c (central (D k)).val * jac (D k) := hN k hk
    have hsc_eq : score c (D k) = (dist c (central (D k)).val * jac (D k)) ^ 2 := rfl
    rw [hsc_eq]
    nlinarith [le_max_left b 1, le_max_right b 1]
  have hdistD : Tendsto (fun k => dist c (central (D k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hDU_zero : Tendsto (fun k => dist (central (D k)).val (central (U k)).val) atTop (𝓝 0) := by
      have hupper : Tendsto (fun k => (Double.cost + 1) / jac (U k)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hjacU).const_mul (Double.cost + 1)
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hupper
      filter_upwards [hD_pack] with k hk
      exact (le_div_iff₀ (jac_pos (U k))).mpr hk.2.2.1.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hdistU.sub hDU_zero)
      (by simpa using hdistU.add hDU_zero)
      (Eventually.of_forall fun k => by
        have := dist_triangle c (central (D k)).val (central (U k)).val; linarith)
      (Eventually.of_forall fun k => by
        have := dist_triangle c (central (U k)).val (central (D k)).val
        rw [dist_comm (central (U k)).val (central (D k)).val] at this; linarith)
  have hdisj : ∀ᶠ k in atTop,
      Disjoint (ball (central (U k)).val (1 / (4 * jac (U k))))
        (ball (central (D k)).val (1 / (4 * jac (D k)))) := by
    filter_upwards [hD_pack] with k hk
    have hne : U k ≠ D k := by
      intro heq; have := hk.1; rw [heq] at this; have := period_pos (D k); omega
    have hcomp := components_disjoint (U k).property (D k).property (fun e => hne (Subtype.ext e))
    exact hcomp.mono (center_estimate (U k)).1 (center_estimate (D k)).1
  have h4r_jac : Tendsto (fun k => 4 * r k * jac (U k)) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hrjac).congr fun k => by ring
  have hclearD : ∀ᶠ k in atTop,
      clear (central (D k)).val (4 * r k) (period (U k) - 1) ∧
      ∀ x ∈ ball (central (D k)).val (4 * r k),
        critical (period (U k) - 1) x = 0 → x = (central (U k)).val := by
    filter_upwards [hwin, hD_pack, h4r_jac.eventually (eventually_gt_atTop (Double.cost + 1))]
      with k hwk hDk hlg
    have hsub : ball (central (D k)).val (4 * r k) ⊆ ball (central (U k)).val (8 * r k) := by
      intro x hx
      rw [Metric.mem_ball] at hx ⊢
      have htri := dist_triangle x (central (D k)).val (central (U k)).val
      have hDU : dist (central (D k)).val (central (U k)).val < 4 * r k := by
        have h1 : dist (central (D k)).val (central (U k)).val * jac (U k) < 4 * r k * jac (U k) :=
          lt_trans hDk.2.2.1 hlg
        exact lt_of_mul_lt_mul_right h1 (jac_pos (U k)).le
      linarith
    exact ⟨fun x hx => hwk.free x (hsub hx), fun x hx hcrit => hwk.only x (hsub hx) hcrit⟩
  exact ⟨U, D, r, hscU, hjacU, hjacD, hscD, hratio_zero, hratio_one, hdistD, hdisj, hclearD, h4r_jac⟩

/-- Original Theorem 5 (Sharpened 4-Cell Master Dichotomy: `HasFixedScalePeer ∨ UniformMicroscopicCascade`):
1. Every `c` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c` unconditionally
   satisfies `HasFixedScalePeer c ∨ UniformMicroscopicCascade c`.
2. `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` holds if and only if
   `HasFixedScalePeer` and `UniformMicroscopicCascade` both have Lebesgue measure zero on
   `InfiniteReturns ∩ remainingBoundary` and `InfiniteReturns ∩ Periods.hidden`. -/
public theorem persistentPairs_uniform_microscopic_cascade_dichotomy :
    (∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨ UniformMicroscopicCascade c) ∧
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ UniformMicroscopicCascade c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ UniformMicroscopicCascade c} = 0) := by
  have hdich : ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨ UniformMicroscopicCascade c := by
    intro c hinf hna hpp
    by_cases hpeer : HasFixedScalePeer c
    · exact Or.inl hpeer
    · refine Or.inr ?_
      have hdeep : DeepDropCascade c :=
        (persistentPairs_unified_fixed_scale_peer_or_deep_cascade.1 hinf hna hpp).resolve_left hpeer
      obtain ⟨H, U, _, _, _, hscU, _, _, hdistU⟩ := hdeep.2 0
      obtain ⟨C₀, hC₀, hcas⟩ :=
        not_hasFixedScalePeer_uniform_microscopic_cascade hpeer (hscU 0) (hdistU 0)
      exact ⟨hdeep, C₀, U 0, hC₀, hscU 0, hdistU 0, hcas⟩
  refine ⟨hdich, ?_⟩
  constructor
  · intro hvol
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact measure_mono_null (fun _ hx => hx.1) hvol
    · exact measure_mono_null (fun _ hx => hx.1) hvol
    · exact measure_mono_null (fun _ hx => hx.1) hvol
    · exact measure_mono_null (fun _ hx => hx.1) hvol
  · rintro ⟨h1, h2, h3, h4⟩
    rw [persistentPairs_unified_fixed_scale_peer_or_deep_cascade.2]
    refine ⟨h1, ?_, h3, ?_⟩
    · refine measure_mono_null (fun c hc => ?_) (measure_union_null h1 h2)
      by_cases hp : HasFixedScalePeer c
      · exact Or.inl ⟨hc.1, hc.2.1, hp⟩
      · refine Or.inr ⟨hc.1, hc.2.1, ?_⟩
        obtain ⟨_, U, _, _, _, hscU, _, _, hdistU⟩ := hc.2.2.2 0
        obtain ⟨C₀, hC₀, hcas⟩ :=
          not_hasFixedScalePeer_uniform_microscopic_cascade hp (hscU 0) (hdistU 0)
        exact ⟨hc.2.2, C₀, U 0, hC₀, hscU 0, hdistU 0, hcas⟩
    · refine measure_mono_null (fun c hc => ?_) (measure_union_null h3 h4)
      by_cases hp : HasFixedScalePeer c
      · exact Or.inl ⟨hc.1, hc.2.1, hp⟩
      · refine Or.inr ⟨hc.1, hc.2.1, ?_⟩
        obtain ⟨_, U, _, _, _, hscU, _, _, hdistU⟩ := hc.2.2.2 0
        obtain ⟨C₀, hC₀, hcas⟩ :=
          not_hasFixedScalePeer_uniform_microscopic_cascade hp (hscU 0) (hdistU 0)
        exact ⟨hc.2.2, C₀, U 0, hC₀, hscU 0, hdistU 0, hcas⟩

end

end MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
