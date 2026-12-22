module

public import MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
public import MandelbrotArea.QuadTransferHiddenMaximalDiskHarnackBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 129: Unconditional Elimination of Exit Door 1 & Mandatory Microscopic Shell-Escape Chains

Pass 128 (`QuadTransferMicroscopicCascadeRigidityBridge.lean`) proved that on `¬HasFixedScalePeer c`,
single uniform constants `C₀ ≥ 1, S₀ ≥ 1, δ₀ > 0` force every hyperbolic component `U` with
`score c U ≥ S₀` and `|dist c (central U) - infDist c Mᶜ| < δ₀` to admit a strictly shorter-period
neighbor `V` locked in `1/4 ≤ dist(V, U) * jac U ≤ C₀` with `jac U < 4 * C₀ * jac V`.

Pass 129 proves that on **both** `remainingBoundary` and `Periods.hidden`, the `¬Ample c` condition
**unconditionally eliminates Exit Door 1** (bounded-score termination inside the shell) via
`AreaDisks.ample_of_scores`, forcing every microscopic descent chain to **escape** a fixed-radius
shell `infDist c Mᶜ + δ₁` with arbitrarily small relative step size `1/K` and uniformly positive
conformal-radius sum:

1. **`not_ample_finite_bounded_score`**:
   On `¬Ample c`, for every `S : ℝ`, `{U : ↑components | score c U < S}` is finite (`Set.Finite`).

2. **`not_ample_not_peer_shell_score_floor`**:
   For every `c ∈ remainingBoundary ∪ Periods.hidden` with `¬Ample c ∧ ¬HasFixedScalePeer c`,
   there exists `C₀ ≥ 1` such that for EVERY `K ≥ 2`, there exists `δ₁ > 0` such that EVERY
   component `U` with `dist c (central U) < infDist c Mᶜ + δ₁` satisfies
   `K * C₀ ≤ dist c (central U) * jac U` and admits a strictly shorter-period neighbor `V`
   locked in `1/4 ≤ dist(V, U) * jac U ≤ C₀` with `jac U < 4 * C₀ * jac V`,
   `dist(V, U) ≤ (1 / K) * dist c (central U)`, and
   `(1 - 1 / K) * dist c (central U) ≤ dist c (central V) ≤ (1 + 1 / K) * dist c (central U)`.

3. **`not_ample_not_peer_mandatory_shell_escape_chain`**:
   By well-founded induction on `period : ℕ`, Exit Door 1 is completely eliminated: for every
   `K ≥ 2` and every `U₀` with `dist c (central U₀) < infDist c Mᶜ + δ₁`, there exists a finite
   strictly-descending escape chain `U : Fin (t + 1) → ↑components` (`1 ≤ t`) starting at `U₀`,
   staying inside `infDist c Mᶜ + δ₁` for all `i < t`, landing in the thin exit shell
   `[infDist c Mᶜ + δ₁, (1 + 1 / K) * (infDist c Mᶜ + δ₁))` at `i = t`, with uniform `[1/4, C₀]`
   step locks, relative step control `1 / K`, and uniformly positive conformal-radius sum
   `infDist c Mᶜ + δ₁ - dist c (central U₀) ≤ C₀ * ∑ i : Fin t, (jac (U i.castSucc))⁻¹`.

4. **`remainingBoundary_escape_chain_diverging_length_and_annulus_hits`**:
   On `remainingBoundary` (`infDist c Mᶜ = 0`) with `¬Ample c ∧ ¬HasFixedScalePeer c` and any
   sequence `H k` with `dist c (central (H k)) → 0`, for every `K ≥ 2`, the mandatory escape chains
   `U_k : Fin (t_k + 1) → ↑components` have **diverging length** `t_k → ∞`, uniformly positive
   conformal-radius sum `δ₁ / (2 * C₀) ≤ ∑ (jac U_k i)⁻¹`, and **hit every intermediate annulus**
   `[r, (1 + 1 / K) * r)` between `dist c (central (H k))` and `δ₁ / (1 + 1 / K)`.

5. **`persistentPairs_mandatory_escape_dichotomy`**:
   Unconditionally sharpens the 4-cell reduction for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   to `{remainingBoundary, Periods.hidden} × {HasFixedScalePeer, UniformMicroscopicCascade ∩ MandatoryShellEscape}`.
-/

namespace MandelbrotArea.QuadTransferMandatoryShellEscapeBridge

noncomputable section

open scoped Topology Real BigOperators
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
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge

/-- Mandatory finite microscopic shell-escape property at parameter `c`:
there exists a uniform constant `C₀ ≥ 1` such that for every relative-step parameter `K ≥ 2`,
there exists a strictly positive shell thickness `δ₁ > 0` such that EVERY hyperbolic component
`U₀` inside `dist c (central U₀) < infDist c Mᶜ + δ₁` initiates a finite strictly-descending
microscopic escape chain `U : Fin (t + 1) → ↑components` (`1 ≤ t`) escaping into the thin shell
`[infDist c Mᶜ + δ₁, (1 + 1 / K) * (infDist c Mᶜ + δ₁))` with `[1/4, C₀]` microscopic locks,
`1 / K` relative step control, and conformal-radius sum
`infDist c Mᶜ + δ₁ - dist c (central U₀) ≤ C₀ * ∑ i : Fin t, (jac (U i.castSucc))⁻¹`. -/
@[expose] public def MandatoryShellEscape (c : ℂ) : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ K : ℝ, 2 ≤ K →
      ∃ δ₁ : ℝ, 0 < δ₁ ∧
        ∀ U₀ : ↑components,
          dist c (central U₀).val < Metric.infDist c Mᶜ + δ₁ →
          ∃ (t : ℕ) (U : Fin (t + 1) → ↑components),
            1 ≤ t ∧
            U 0 = U₀ ∧
            Metric.infDist c Mᶜ + δ₁ ≤ dist c (central (U (Fin.last t))).val ∧
            dist c (central (U (Fin.last t))).val < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁) ∧
            (∀ i : Fin t, dist c (central (U i.castSucc)).val < Metric.infDist c Mᶜ + δ₁) ∧
            (∀ i : Fin t, period (U i.succ) < period (U i.castSucc)) ∧
            (∀ i : Fin t,
              1 / 4 ≤ dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ∧
              dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ≤ C₀) ∧
            (∀ i : Fin t, jac (U i.castSucc) < 4 * C₀ * jac (U i.succ)) ∧
            (∀ i : Fin t,
              dist (central (U i.succ)).val (central (U i.castSucc)).val ≤
                (1 / K) * dist c (central (U i.castSucc)).val) ∧
            Metric.infDist c Mᶜ + δ₁ - dist c (central U₀).val ≤
              C₀ * ∑ i : Fin t, (jac (U i.castSucc))⁻¹

private lemma infDist_Mc_eq_zero_of_remainingBoundary {c : ℂ} (hrb : c ∈ remainingBoundary) :
    Metric.infDist c Mᶜ = 0 := by
  have h := hrb.1
  rw [frontier_eq_closure_inter_closure] at h
  exact Metric.infDist_zero_of_mem_closure h.2

private lemma infDist_lt_dist_central {c : ℂ}
    (hc : c ∈ remainingBoundary ∨ c ∈ Periods.hidden) (U : ↑components) :
    Metric.infDist c Mᶜ < dist c (central U).val := by
  rcases hc with hrb | hh
  · rw [infDist_Mc_eq_zero_of_remainingBoundary hrb]
    have hnot_att : c ∉ attracting := (frontier_subset hrb.1).2
    have hne : c ≠ (central U).val := fun heq => by
      apply hnot_att
      rw [heq]
      exact centers_subset (central U).property
    exact dist_pos.mpr hne
  · obtain ⟨hR₀, hball_hid, _, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
    have hballU : ball (central U).val (1 / (4 * jac U)) ⊆ U.val := (center_estimate U).1
    have hrU : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith [jac_pos U])
    have hdisj : Disjoint (ball c (Metric.infDist c Mᶜ)) (ball (central U).val (1 / (4 * jac U))) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hxh : x ∈ Periods.hidden := hball_hid hx1
      have hxa : x ∈ attracting := by
        obtain ⟨y, _, hy⟩ := U.property
        exact connectedComponentIn_subset attracting y (hy ▸ hballU hx2)
      exact hxh.2 (subset_closure hxa)
    by_contra hle
    push Not at hle
    set R₀ := Metric.infDist c Mᶜ
    set a := (central U).val
    set rU := 1 / (4 * jac U)
    by_cases hca : c = a
    · exact Set.disjoint_left.mp hdisj (mem_ball_self hR₀) (hca ▸ mem_ball_self hrU)
    · have hd_pos : 0 < dist a c := dist_pos.mpr (Ne.symm hca)
      let t : ℝ := R₀ / (R₀ + rU)
      have ht0 : 0 < t := div_pos hR₀ (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let x : ℂ := c + (t : ℂ) * (a - c)
      have hx1 : x ∈ ball c R₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x - c = (t : ℂ) * (a - c) := by dsimp only [x]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
        have hlt : dist a c < R₀ + rU := by rw [dist_comm]; linarith
        have h1 : t * dist a c < t * (R₀ + rU) := mul_lt_mul_of_pos_left hlt ht0
        have h2 : t * (R₀ + rU) = R₀ := by dsimp only [t]; field_simp [(show R₀ + rU ≠ 0 by linarith)]
        linarith
      have hx2 : x ∈ ball a rU := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x - a = ((1 - t : ℝ) : ℂ) * (c - a) := by
          dsimp only [x]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          ← dist_eq_norm, dist_comm c a]
        have hlt : dist a c < R₀ + rU := by rw [dist_comm]; linarith
        have h1 : (1 - t) * dist a c < (1 - t) * (R₀ + rU) :=
          mul_lt_mul_of_pos_left hlt (by linarith)
        have h2 : (1 - t) * (R₀ + rU) = rU := by
          dsimp only [t]; field_simp [(show R₀ + rU ≠ 0 by linarith)]; ring
        linarith
      exact Set.disjoint_left.mp hdisj hx1 hx2

/-- Original Theorem 1 (Finiteness of Bounded-Score Components on `¬Ample c`):
If `¬Ample c`, then for every `S : ℝ`, the set `{U : ↑components | score c U < S}` is finite. -/
public theorem not_ample_finite_bounded_score
    {c : ℂ} (hna : ¬Ample c) (S : ℝ) :
    {U : ↑components | score c U < S}.Finite := by
  by_contra hinf
  have hInf : {U : ↑components | score c U < S}.Infinite := hinf
  obtain ⟨f, hfinj⟩ := hInf.natEmbedding
  let U : ℕ → ↑components := fun j => (f j).val
  have hUinj : Function.Injective U := fun i j hij => hfinj (Subtype.ext hij)
  let K : ℝ := max S 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right S 1)
  have hsc : ∀ j : ℕ, score c (U j) ≤ K * ((j : ℝ) + 1) := by
    intro j
    have hlt : score c (U j) < S := (f j).property
    have hleK : score c (U j) ≤ K := hlt.le.trans (le_max_left S 1)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    calc score c (U j) ≤ K := hleK
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * ((j : ℝ) + 1) := mul_le_mul_of_nonneg_left hj1 hKpos.le
  exact hna (ample_of_scores U hUinj hKpos hsc)

/-- Original Theorem 2 (Uniform Shell Score Floor & Arbitrary Relative Step Control):
For every `c ∈ remainingBoundary ∪ Periods.hidden` with `¬Ample c ∧ ¬HasFixedScalePeer c`,
there exists `C₀ ≥ 1` such that for every `K ≥ 2`, there exists `δ₁ > 0` such that EVERY
hyperbolic component `U` with `dist c (central U) < infDist c Mᶜ + δ₁` satisfies
`K * C₀ ≤ dist c (central U) * jac U` and admits a strictly shorter-period neighbor `V`
with `1/4 ≤ dist(V, U) * jac U ≤ C₀`, `jac U < 4 * C₀ * jac V`,
`dist(V, U) ≤ (1 / K) * dist c (central U)`, and
`(1 - 1 / K) * dist c (central U) ≤ dist c (central V) ≤ (1 + 1 / K) * dist c (central U)`. -/
public theorem not_ample_not_peer_shell_score_floor
    {c : ℂ} (hc : c ∈ remainingBoundary ∨ c ∈ Periods.hidden)
    (hna : ¬Ample c) (hno : ¬HasFixedScalePeer c) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ K : ℝ, 2 ≤ K →
        ∃ δ₁ : ℝ, 0 < δ₁ ∧
          ∀ U : ↑components,
            dist c (central U).val < Metric.infDist c Mᶜ + δ₁ →
            K * C₀ ≤ dist c (central U).val * jac U ∧
            ∃ V : ↑components,
              period V < period U ∧
              1 / 4 ≤ dist (central V).val (central U).val * jac U ∧
              dist (central V).val (central U).val * jac U ≤ C₀ ∧
              jac U < 4 * C₀ * jac V ∧
              dist (central V).val (central U).val ≤ (1 / K) * dist c (central U).val ∧
              (1 - 1 / K) * dist c (central U).val ≤ dist c (central V).val ∧
              dist c (central V).val ≤ (1 + 1 / K) * dist c (central U).val := by
  obtain ⟨C₀, S₀, δ₀, hC₀, hS₀, hδ₀, hstep⟩ :=
    not_hasFixedScalePeer_uniform_microscopic_predecessor hno
  refine ⟨C₀, hC₀, fun K hK => ?_⟩
  let S₁ : ℝ := max S₀ ((K * C₀) ^ 2)
  have hfin : {U : ↑components | score c U < S₁}.Finite :=
    not_ample_finite_bounded_score hna S₁
  have hδ₁_ex : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      ∀ U ∈ {U : ↑components | score c U < S₁},
        Metric.infDist c Mᶜ + δ₁ ≤ dist c (central U).val := by
    classical
    let F : Finset ↑components := hfin.toFinset
    by_cases hne : F.Nonempty
    · let g : ↑components → ℝ := fun U => dist c (central U).val - Metric.infDist c Mᶜ
      obtain ⟨Umin, hUmin_mem, hUmin_le⟩ := F.exists_min_image g hne
      have hg_pos : 0 < g Umin := sub_pos.mpr (infDist_lt_dist_central hc Umin)
      refine ⟨min δ₀ (g Umin), lt_min hδ₀ hg_pos, min_le_left _ _, fun U hU => ?_⟩
      have hUF : U ∈ F := hfin.mem_toFinset.mpr hU
      have hle := hUmin_le U hUF
      have hmin : min δ₀ (g Umin) ≤ g Umin := min_le_right _ _
      dsimp only [g] at hle hmin
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨δ₀, hδ₀, le_rfl, fun U hU => ?_⟩
      have hUF : U ∈ F := hfin.mem_toFinset.mpr hU
      rw [hne] at hUF
      exact absurd hUF (Finset.notMem_empty U)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_out⟩ := hδ₁_ex
  refine ⟨δ₁, hδ₁_pos, fun U hU_in => ?_⟩
  have hsc_ge : S₁ ≤ score c U := by
    by_contra hlt
    push Not at hlt
    have hge := hδ₁_out U hlt
    linarith
  have hsc₀ : S₀ ≤ score c U := (le_max_left _ _).trans hsc_ge
  have hdj_sq : (K * C₀) ^ 2 ≤ (dist c (central U).val * jac U) ^ 2 :=
    (le_max_right _ _).trans hsc_ge
  have hdj_ge : K * C₀ ≤ dist c (central U).val * jac U := by
    have hnonneg : 0 ≤ dist c (central U).val * jac U := mul_nonneg dist_nonneg (jac_pos U).le
    have hKC_pos : 0 ≤ K * C₀ := by positivity
    nlinarith
  have hgt_inf : Metric.infDist c Mᶜ < dist c (central U).val := infDist_lt_dist_central hc U
  have habs : |dist c (central U).val - Metric.infDist c Mᶜ| < δ₀ := by
    rw [abs_of_pos (sub_pos.mpr hgt_inf)]
    linarith
  obtain ⟨V, hVper, hVlo, hVhi, hVjac⟩ := hstep U hsc₀ habs
  have hKpos : 0 < K := by linarith
  have hjacU : 0 < jac U := jac_pos U
  have hrel : dist (central V).val (central U).val ≤ (1 / K) * dist c (central U).val := by
    have h1 : K * (dist (central V).val (central U).val * jac U) ≤ K * C₀ :=
      mul_le_mul_of_nonneg_left hVhi hKpos.le
    have h2 : K * (dist (central V).val (central U).val * jac U) ≤ dist c (central U).val * jac U :=
      h1.trans hdj_ge
    have h3 : K * dist (central V).val (central U).val ≤ dist c (central U).val :=
      le_of_mul_le_mul_right (by linarith) hjacU
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hKpos]
    linarith
  have htri_lo : (1 - 1 / K) * dist c (central U).val ≤ dist c (central V).val := by
    have htri := dist_triangle c (central V).val (central U).val
    linarith
  have htri_hi : dist c (central V).val ≤ (1 + 1 / K) * dist c (central U).val := by
    have htri := dist_triangle c (central U).val (central V).val
    rw [dist_comm (central U).val (central V).val] at htri
    linarith
  exact ⟨hdj_ge, V, hVper, hVlo, hVhi, hVjac, hrel, htri_lo, htri_hi⟩

/-- Original Theorem 3 (Mandatory Finite Shell-Escape Chain — Exit Door 1 Eliminated):
Every `c ∈ remainingBoundary ∪ Periods.hidden` with `¬Ample c ∧ ¬HasFixedScalePeer c`
unconditionally satisfies `MandatoryShellEscape c`: starting from ANY component `U₀` inside
`infDist c Mᶜ + δ₁`, well-founded period descent produces a finite escape chain landing in
`[infDist c Mᶜ + δ₁, (1 + 1 / K) * (infDist c Mᶜ + δ₁))` with uniformly positive conformal-radius
sum `infDist c Mᶜ + δ₁ - dist c (central U₀) ≤ C₀ * ∑ i : Fin t, (jac (U i.castSucc))⁻¹`. -/
public theorem not_ample_not_peer_mandatory_shell_escape_chain
    {c : ℂ} (hc : c ∈ remainingBoundary ∨ c ∈ Periods.hidden)
    (hna : ¬Ample c) (hno : ¬HasFixedScalePeer c) :
    MandatoryShellEscape c := by
  obtain ⟨C₀, hC₀, hfloor⟩ := not_ample_not_peer_shell_score_floor hc hna hno
  refine ⟨C₀, hC₀, fun K hK => ?_⟩
  obtain ⟨δ₁, hδ₁, hstep⟩ := hfloor K hK
  refine ⟨δ₁, hδ₁, fun U₀ hU₀ => ?_⟩
  have hind : ∀ p : ℕ, ∀ U₀ : ↑components, period U₀ = p →
      dist c (central U₀).val < Metric.infDist c Mᶜ + δ₁ →
      ∃ (t : ℕ) (U : Fin (t + 1) → ↑components),
        1 ≤ t ∧
        U 0 = U₀ ∧
        Metric.infDist c Mᶜ + δ₁ ≤ dist c (central (U (Fin.last t))).val ∧
        dist c (central (U (Fin.last t))).val < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁) ∧
        (∀ i : Fin t, dist c (central (U i.castSucc)).val < Metric.infDist c Mᶜ + δ₁) ∧
        (∀ i : Fin t, period (U i.succ) < period (U i.castSucc)) ∧
        (∀ i : Fin t,
          1 / 4 ≤ dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ∧
          dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) ≤ C₀) ∧
        (∀ i : Fin t, jac (U i.castSucc) < 4 * C₀ * jac (U i.succ)) ∧
        (∀ i : Fin t,
          dist (central (U i.succ)).val (central (U i.castSucc)).val ≤
            (1 / K) * dist c (central (U i.castSucc)).val) ∧
        Metric.infDist c Mᶜ + δ₁ - dist c (central U₀).val ≤
          C₀ * ∑ i : Fin t, (jac (U i.castSucc))⁻¹ := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro U₀ hp hU₀_in
      obtain ⟨_, V, hVper, hVlo, hVhi, hVjac, hVrel, _, hVhi_dist⟩ := hstep U₀ hU₀_in
      have hKpos : 0 < K := by linarith
      have h1K_pos : 0 < 1 + 1 / K := by positivity
      have hV_step_rad : dist (central V).val (central U₀).val ≤ C₀ * (jac U₀)⁻¹ := by
        have h1 : dist (central V).val (central U₀).val ≤ C₀ / jac U₀ :=
          (le_div_iff₀ (jac_pos U₀)).mpr hVhi
        rwa [div_eq_mul_inv] at h1
      by_cases hV_out : Metric.infDist c Mᶜ + δ₁ ≤ dist c (central V).val
      · let U : Fin 2 → ↑components := Fin.cons U₀ (fun _ => V)
        refine ⟨1, U, le_rfl, rfl, hV_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hlt : (1 + 1 / K) * dist c (central U₀).val <
              (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁) :=
            mul_lt_mul_of_pos_left hU₀_in h1K_pos
          exact hVhi_dist.trans_lt hlt
        · intro i; fin_cases i; exact hU₀_in
        · intro i; fin_cases i; exact hVper
        · intro i; fin_cases i; exact ⟨hVlo, hVhi⟩
        · intro i; fin_cases i; exact hVjac
        · intro i; fin_cases i; exact hVrel
        · simp only [Fin.sum_univ_one]
          have htri := dist_triangle c (central U₀).val (central V).val
          rw [dist_comm (central U₀).val (central V).val] at htri
          change Metric.infDist c Mᶜ + δ₁ - dist c (central U₀).val ≤ C₀ * (jac U₀)⁻¹
          linarith
      · push Not at hV_out
        obtain ⟨t, W, ht1, hW0, hW_out, hW_thin, hW_in, hW_per, hW_lock, hW_jac, hW_rel, hW_sum⟩ :=
          ih (period V) (hp ▸ hVper) V rfl hV_out
        let U : Fin (t + 1 + 1) → ↑components := Fin.cons U₀ W
        refine ⟨t + 1, U, by omega, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [U]
          rw [show Fin.last (t + 1) = (Fin.last t).succ by rfl, Fin.cons_succ]
          exact hW_out
        · dsimp only [U]
          rw [show Fin.last (t + 1) = (Fin.last t).succ by rfl, Fin.cons_succ]
          exact hW_thin
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hU₀_in
          · simpa [U] using hW_in j
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [U, hW0] using hVper
          · simpa [U] using hW_per j
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [U, hW0] using And.intro hVlo hVhi
          · simpa [U] using hW_lock j
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [U, hW0] using hVjac
          · simpa [U] using hW_jac j
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [U, hW0] using hVrel
          · simpa [U] using hW_rel j
        · rw [Fin.sum_univ_succ]
          have h0 : U (0 : Fin (t + 1)).castSucc = U₀ := rfl
          have hrest : ∀ j : Fin t, U j.succ.castSucc = W j.castSucc := fun j => rfl
          simp only [h0, hrest, mul_add]
          have htri := dist_triangle c (central U₀).val (central V).val
          rw [dist_comm (central U₀).val (central V).val] at htri
          linarith
  exact hind (period U₀) U₀ rfl hU₀

/-- Original Theorem 4 (Diverging Chain Length, Conformal-Radius Sum, and Every-Annulus Hit on `remainingBoundary`):
For `c ∈ remainingBoundary` (`infDist c Mᶜ = 0`) with `¬Ample c ∧ ¬HasFixedScalePeer c` and any
sequence `H : ℕ → ↑components` with `dist c (central (H k)) → 0`, for every `K ≥ 2` there exist
`C₀ ≥ 1`, `δ₁ > 0`, and mandatory escape chains `(t k, U k)` starting at `H k` such that:
1. **Diverging length:** `t k → ∞`;
2. **Uniformly positive conformal-radius sum:** `∀ᶠ k, δ₁ / (2 * C₀) ≤ ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹`;
3. **Every intermediate annulus hit:** for all large `k` and every `r` with
   `dist c (central (H k)) < r` and `(1 + 1 / K) * r < δ₁`, there exists `i : Fin (t k)` such that
   `r ≤ dist c (central (U k i.castSucc)) < (1 + 1 / K) * r`. -/
public theorem remainingBoundary_escape_chain_diverging_length_and_annulus_hits
    {c : ℂ} (hrb : c ∈ remainingBoundary) (hna : ¬Ample c) (hno : ¬HasFixedScalePeer c)
    {H : ℕ → ↑components}
    (hdist : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ K : ℝ, 2 ≤ K →
        ∃ δ₁ : ℝ, 0 < δ₁ ∧
          ∃ (t : ℕ → ℕ) (U : ∀ k : ℕ, Fin (t k + 1) → ↑components),
            Tendsto t atTop atTop ∧
            (∀ᶠ k in atTop,
              U k 0 = H k ∧
              δ₁ / (2 * C₀) ≤ ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹ ∧
              ∀ r : ℝ, dist c (central (H k)).val < r → (1 + 1 / K) * r < δ₁ →
                ∃ i : Fin (t k),
                  r ≤ dist c (central (U k i.castSucc)).val ∧
                  dist c (central (U k i.castSucc)).val < (1 + 1 / K) * r) := by
  obtain ⟨C₀, hC₀, hmand⟩ :=
    not_ample_not_peer_mandatory_shell_escape_chain (Or.inl hrb) hna hno
  have hinf0 : Metric.infDist c Mᶜ = 0 := infDist_Mc_eq_zero_of_remainingBoundary hrb
  refine ⟨C₀, hC₀, fun K hK => ?_⟩
  obtain ⟨δ₁, hδ₁, hchain⟩ := hmand K hK
  have hKpos : 0 < K := by linarith
  have h1K_gt1 : 1 < 1 + 1 / K := by
    have : 0 < 1 / K := div_pos one_pos hKpos
    linarith
  have hsmall : ∀ᶠ k in atTop, dist c (central (H k)).val < δ₁ / 2 := by
    have := (Metric.tendsto_atTop.mp hdist) (δ₁ / 2) (half_pos hδ₁)
    obtain ⟨N, hN⟩ := this
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    exact h1
  have hex : ∀ k : ℕ, ∃ (tk : ℕ) (Uk : Fin (tk + 1) → ↑components),
      dist c (central (H k)).val < δ₁ →
        1 ≤ tk ∧
        Uk 0 = H k ∧
        δ₁ ≤ dist c (central (Uk (Fin.last tk))).val ∧
        (∀ i : Fin tk, dist c (central (Uk i.castSucc)).val < δ₁) ∧
        (∀ i : Fin tk, dist (central (Uk i.succ)).val (central (Uk i.castSucc)).val ≤
          (1 / K) * dist c (central (Uk i.castSucc)).val) ∧
        δ₁ - dist c (central (H k)).val ≤ C₀ * ∑ i : Fin tk, (jac (Uk i.castSucc))⁻¹ := by
    intro k
    by_cases hk : dist c (central (H k)).val < δ₁
    · obtain ⟨tk, Uk, h1, h0, hout, _, hin, _, _, _, hrel, hsum⟩ :=
        hchain (H k) (by rwa [hinf0, zero_add])
      rw [hinf0, zero_add] at hout hin hsum
      exact ⟨tk, Uk, fun _ => ⟨h1, h0, hout, hin, hrel, hsum⟩⟩
    · exact ⟨0, fun _ => H k, fun hlt => absurd hlt hk⟩
  choose t U hU using hex
  have ht_top : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let ε : ℝ := min (δ₁ / 2) (δ₁ / (1 + 1 / K) ^ B)
    have hε : 0 < ε := lt_min (half_pos hδ₁) (div_pos hδ₁ (pow_pos (by linarith) B))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdist) ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hd_lt : dist c (central (H k)).val < ε := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at this
    have hd_δ : dist c (central (H k)).val < δ₁ :=
      hd_lt.trans_le ((min_le_left _ _).trans (by linarith))
    obtain ⟨_, h0, hout, _, hrel, _⟩ := hU k hd_δ
    have hgrow : ∀ i : Fin (t k + 1),
        dist c (central (U k i)).val ≤ (1 + 1 / K) ^ (i : ℕ) * dist c (central (H k)).val := by
      intro i
      induction i using Fin.induction with
      | zero => simp [h0]
      | succ j ih =>
        have htri := dist_triangle c (central (U k j.castSucc)).val (central (U k j.succ)).val
        rw [dist_comm (central (U k j.castSucc)).val (central (U k j.succ)).val] at htri
        have hstep1 : dist c (central (U k j.succ)).val ≤
            (1 + 1 / K) * dist c (central (U k j.castSucc)).val := by
          linarith [hrel j]
        have h1K_nn : 0 ≤ 1 + 1 / K := by linarith
        calc dist c (central (U k j.succ)).val
            ≤ (1 + 1 / K) * dist c (central (U k j.castSucc)).val := hstep1
          _ ≤ (1 + 1 / K) * ((1 + 1 / K) ^ (j : ℕ) * dist c (central (H k)).val) :=
              mul_le_mul_of_nonneg_left ih h1K_nn
          _ = (1 + 1 / K) ^ ((j.succ : ℕ)) * dist c (central (H k)).val := by
              rw [Fin.val_succ, pow_succ]; ring
    have hlast := hgrow (Fin.last (t k))
    simp only [Fin.val_last] at hlast
    have hbound : δ₁ ≤ (1 + 1 / K) ^ (t k) * dist c (central (H k)).val := hout.trans hlast
    have hd_B : dist c (central (H k)).val < δ₁ / (1 + 1 / K) ^ B :=
      hd_lt.trans_le (min_le_right _ _)
    have hpow_lt : (1 + 1 / K) ^ B * dist c (central (H k)).val < δ₁ := by
      rwa [lt_div_iff₀ (pow_pos (by linarith) B), mul_comm] at hd_B
    by_contra hltB
    push Not at hltB
    have hpow_le : (1 + 1 / K) ^ (t k) ≤ (1 + 1 / K) ^ B :=
      pow_le_pow_right₀ h1K_gt1.le hltB.le
    have h1 : (1 + 1 / K) ^ (t k) * dist c (central (H k)).val ≤
        (1 + 1 / K) ^ B * dist c (central (H k)).val :=
      mul_le_mul_of_nonneg_right hpow_le dist_nonneg
    linarith
  refine ⟨δ₁, hδ₁, t, U, ht_top, ?_⟩
  filter_upwards [hsmall] with k hsk
  have hd_δ : dist c (central (H k)).val < δ₁ := by linarith
  obtain ⟨ht1, h0, hout, hin, hrel, hsum⟩ := hU k hd_δ
  refine ⟨h0, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 2 * C₀)]
    linarith
  · intro r hr_lo hr_hi
    have hex_ge : ∃ m : ℕ, ∃ hm : m < t k + 1, r ≤ dist c (central (U k ⟨m, hm⟩)).val :=
      ⟨t k, Nat.lt_succ_self (t k), by
        have h1 : r < δ₁ := by
          have : r < (1 + 1 / K) * r := by
            have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg hr_lo
            nlinarith
          linarith
        exact h1.le.trans hout⟩
    classical
    let m : ℕ := Nat.find hex_ge
    obtain ⟨hm_lt, hm_ge⟩ := Nat.find_spec hex_ge
    have hm_pos : 0 < m := by
      by_contra h0m
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0m
      have : r ≤ dist c (central (H k)).val := by
        have hEq : U k ⟨m, hm_lt⟩ = H k := by
          have : (⟨m, hm_lt⟩ : Fin (t k + 1)) = 0 := Fin.ext hm0
          rw [this, h0]
        rwa [hEq] at hm_ge
      linarith
    let j : Fin (t k) := ⟨m - 1, by omega⟩
    have hj_lt : dist c (central (U k j.castSucc)).val < r := by
      by_contra hge
      push Not at hge
      have hmin := Nat.find_min hex_ge (show m - 1 < m by omega)
      exact hmin ⟨by omega, hge⟩
    have hstep_m : dist c (central (U k ⟨m, hm_lt⟩)).val < (1 + 1 / K) * r := by
      have hEq : j.succ = ⟨m, hm_lt⟩ := Fin.ext (by simp [j]; omega)
      rw [← hEq]
      have htri := dist_triangle c (central (U k j.castSucc)).val (central (U k j.succ)).val
      rw [dist_comm (central (U k j.castSucc)).val (central (U k j.succ)).val] at htri
      have h1 : dist c (central (U k j.succ)).val ≤ (1 + 1 / K) * dist c (central (U k j.castSucc)).val := by
        linarith [hrel j]
      have h2 : (1 + 1 / K) * dist c (central (U k j.castSucc)).val < (1 + 1 / K) * r :=
        mul_lt_mul_of_pos_left hj_lt (by linarith)
      exact h1.trans_lt h2
    have hm_lt_t : m < t k := by
      by_contra hge
      have hmt : m = t k := by omega
      have hEq : (⟨m, hm_lt⟩ : Fin (t k + 1)) = Fin.last (t k) := Fin.ext hmt
      rw [hEq] at hstep_m
      linarith
    exact ⟨⟨m, hm_lt_t⟩, hm_ge, hstep_m⟩

/-- Original Theorem 5 (Sharpened 4-Cell Master Dichotomy with Mandatory Shell Escape):
1. Every `c ∈ remainingBoundary ∪ Periods.hidden` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c`
   unconditionally satisfies `HasFixedScalePeer c ∨ (UniformMicroscopicCascade c ∧ MandatoryShellEscape c)`.
2. `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` holds if and only if `HasFixedScalePeer` and
   `UniformMicroscopicCascade ∧ MandatoryShellEscape` both have Lebesgue measure zero on
   `InfiniteReturns ∩ remainingBoundary` and `InfiniteReturns ∩ Periods.hidden`. -/
public theorem persistentPairs_mandatory_escape_dichotomy :
    (∀ {c : ℂ}, (c ∈ remainingBoundary ∨ c ∈ Periods.hidden) →
      InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨ (UniformMicroscopicCascade c ∧ MandatoryShellEscape c)) ∧
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0) := by
  have hdich : ∀ {c : ℂ}, (c ∈ remainingBoundary ∨ c ∈ Periods.hidden) →
      InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨ (UniformMicroscopicCascade c ∧ MandatoryShellEscape c) := by
    intro c hc hinf hna hpp
    by_cases hp : HasFixedScalePeer c
    · exact Or.inl hp
    · refine Or.inr ⟨?_, not_ample_not_peer_mandatory_shell_escape_chain hc hna hp⟩
      exact (persistentPairs_uniform_microscopic_cascade_dichotomy.1 hinf hna hpp).resolve_left hp
  refine ⟨hdich, ?_⟩
  constructor
  · intro hvol
    exact ⟨measure_mono_null (fun _ hx => hx.1) hvol,
           measure_mono_null (fun _ hx => hx.1) hvol,
           measure_mono_null (fun _ hx => hx.1) hvol,
           measure_mono_null (fun _ hx => hx.1) hvol⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [persistentPairs_uniform_microscopic_cascade_dichotomy.2]
    have hamp_null : volume {c : ℂ | c ∈ M ∧ Ample c} = 0 := ample_null
    refine ⟨h1, ?_, h3, ?_⟩
    · refine measure_mono_null (fun c hc => ?_)
        (measure_union_null hamp_null (measure_union_null h1 h2))
      by_cases ha : Ample c
      · exact Or.inl ⟨hc.1.exceptional_mem.1, ha⟩
      · by_cases hp : HasFixedScalePeer c
        · exact Or.inr (Or.inl ⟨hc.1, hc.2.1, hp⟩)
        · exact Or.inr (Or.inr ⟨hc.1, hc.2.1, hc.2.2,
            not_ample_not_peer_mandatory_shell_escape_chain (Or.inl hc.2.1) ha hp⟩)
    · refine measure_mono_null (fun c hc => ?_)
        (measure_union_null hamp_null (measure_union_null h3 h4))
      by_cases ha : Ample c
      · exact Or.inl ⟨hc.1.exceptional_mem.1, ha⟩
      · by_cases hp : HasFixedScalePeer c
        · exact Or.inr (Or.inl ⟨hc.1, hc.2.1, hp⟩)
        · exact Or.inr (Or.inr ⟨hc.1, hc.2.1, hc.2.2,
            not_ample_not_peer_mandatory_shell_escape_chain (Or.inr hc.2.1) ha hp⟩)

end

end MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
