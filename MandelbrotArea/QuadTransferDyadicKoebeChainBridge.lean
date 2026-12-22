module

public import MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 130: All-Scales Dyadic Koebe Chains, Cauchy–Schwarz Area Bounds, and Satellite Peer Isolation

Pass 129 (`QuadTransferMandatoryShellEscapeBridge.lean`) unconditionally eliminated Exit Door 1 on
both `remainingBoundary` and `Periods.hidden`, proving that on `¬Ample c ∧ ¬HasFixedScalePeer c`,
every component inside `infDist c Mᶜ + δ₁` initiates a mandatory strictly-descending microscopic
escape chain with uniformly positive conformal-radius sum.

Pass 130 pushes both fronts sharply forward with 5 original, unconditional theorems:

1. **`remainingBoundary_dyadic_annulus_koebe_chain`** (All-Scales Dyadic Annulus Sub-Chains):
   On `remainingBoundary` (`infDist c Mᶜ = 0`) with `¬Ample c ∧ ¬HasFixedScalePeer c` and any
   sequence `H k` with `dist c (central (H k)) → 0`, for EVERY `K ≥ 4` there exists `δ₁ > 0`
   such that for EVERY dyadic scale `0 < r` with `2 * r < δ₁`, there exists a finite chain of
   pairwise distinct components `V : Fin (m + 1) → ↑components` (`1 ≤ m`) staying strictly inside
   the dyadic annulus `r / 2 ≤ dist c (central (V i)) ≤ 2 * r` with:
   - strict period descent `period (V i.succ) < period (V i.castSucc)`,
   - uniform `[1/4, C₀]` microscopic step locks and `jac (V i.castSucc) < 4 * C₀ * jac (V i.succ)`,
   - conformal-radius sum `r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹`,
   - and diverging step count inside the single dyadic annulus: `K ≤ 4 * (m : ℝ)`.

2. **`dyadic_koebe_chain_diameter_and_cauchy_schwarz_area`** (Diameter, Cauchy–Schwarz Area & Score):
   For any pairwise distinct chain `V : Fin (m + 1) → ↑components` (`1 ≤ m`) in `[r/2, 2*r]` with
   `r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹`:
   - total hyperbolic-component diameter lower bound:
     `r / (8 * C₀) ≤ ∑ i : Fin m, Metric.diam (V i.castSucc).val`;
   - exact Cauchy–Schwarz total area lower bound (using `π ≤ jac U ^ 2 * volume.real U.val`):
     `π * r ^ 2 / (4 * C₀ ^ 2 * (m : ℝ)) ≤ ∑ i : Fin m, volume.real (V i.castSucc).val`;
   - pigeonhole maximal-element conformal-radius and score upper bound:
     `∃ i₀ : Fin m, r / (2 * C₀ * (m : ℝ)) ≤ (jac (V i₀.castSucc))⁻¹ ∧ score c (V i₀.castSucc) ≤ 16 * C₀ ^ 2 * (m : ℝ) ^ 2`.

3. **`hidden_shell_koebe_chain_conformal_and_area_bounds`** (Front A on `Periods.hidden`):
   On `Periods.hidden` (`R₀ = infDist c Mᶜ > 0`) with `¬Ample c ∧ ¬HasFixedScalePeer c` and
   `dist c (central (H k)) → R₀`, for every `K ≥ 2` the mandatory escape chains `(t k, U k)`
   eventually satisfy `δ₁ / (2 * C₀) ≤ ∑ (jac U_k i)⁻¹`, `δ₁ / (8 * C₀) ≤ ∑ diam (U_k i)`,
   Cauchy–Schwarz area `π * δ₁ ^ 2 / (4 * C₀ ^ 2 * (t k : ℝ)) ≤ ∑ volume.real (U_k i)`, and
   diverging step count `K * δ₁ / (2 * (R₀ + δ₁)) ≤ (t k : ℝ)`.

4. **`hasFixedScalePeer_satellite_sharp_peer_isolation`** (Front B — Doubling Satellite Isolation):
   On `HasFixedScalePeer c`, for the peer/satellite sequence `(U k, D k)` and EVERY `M > 0`,
   eventually EVERY hyperbolic component `W ≠ U k` with `period W ≤ period (U k)` satisfies
   `M * dist (central (D k)) (central (U k)) < dist (central W) (central (D k))` and
   `M / jac (U k) < dist (central W) (central (D k))` (so `U k` is asymptotically infinitely
   closer to `D k` than every other component of period `≤ period (U k)`).

5. **`persistentPairs_dyadic_koebe_chain_dichotomy`**:
   Sharpens the 4-cell reduction on `remainingBoundary` unconditionally to
   `HasFixedScalePeer c ∨ (UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧ DyadicKoebeChain c)`.
-/

namespace MandelbrotArea.QuadTransferDyadicKoebeChainBridge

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
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge

/-- All-scales dyadic Koebe-chain property at parameter `c`:
there exists a uniform `C₀ ≥ 1` such that for every `K ≥ 4` there is `δ₁ > 0` where EVERY
dyadic annulus `[r / 2, 2 * r]` (`0 < r`, `2 * r < δ₁`) contains a strictly-descending `[1/4, C₀]`
microscopic chain `V : Fin (m + 1) → ↑components` (`1 ≤ m`) with `K ≤ 4 * (m : ℝ)`,
conformal-radius sum `r / (2 * C₀) ≤ ∑ (jac V_i)⁻¹`, diameter sum `r / (8 * C₀) ≤ ∑ diam(V_i)`,
and Cauchy–Schwarz area sum `π * r ^ 2 / (4 * C₀ ^ 2 * m) ≤ ∑ volume.real (V_i)`. -/
@[expose] public def DyadicKoebeChain (c : ℂ) : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ K : ℝ, 4 ≤ K →
      ∃ δ₁ : ℝ, 0 < δ₁ ∧
        ∀ r : ℝ, 0 < r → 2 * r < δ₁ →
          ∃ (m : ℕ) (V : Fin (m + 1) → ↑components),
            1 ≤ m ∧
            K ≤ 4 * (m : ℝ) ∧
            (∀ i : Fin (m + 1), r / 2 ≤ dist c (central (V i)).val ∧ dist c (central (V i)).val ≤ 2 * r) ∧
            (∀ i : Fin m, period (V i.succ) < period (V i.castSucc)) ∧
            (∀ i : Fin m,
              1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ∧
              dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ≤ C₀) ∧
            (∀ i : Fin m, jac (V i.castSucc) < 4 * C₀ * jac (V i.succ)) ∧
            r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ ∧
            r / (8 * C₀) ≤ ∑ i : Fin m, Metric.diam (V i.castSucc).val ∧
            π * r ^ 2 / (4 * C₀ ^ 2 * (m : ℝ)) ≤ ∑ i : Fin m, volume.real (V i.castSucc).val

private lemma sq_sum_le_card_mul_sum_sq_fin {m : ℕ} (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, f i ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
      2 * (m : ℝ) * (∑ i : Fin m, f i ^ 2) - 2 * (∑ i : Fin m, f i) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
        (m : ℝ) * f i ^ 2 - 2 * f i * (∑ j : Fin m, f j) + ∑ j : Fin m, f j ^ 2 := by
      intro i
      have hsq : ∀ j : Fin m, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ i : Fin m, 2 * f i * (∑ j : Fin m, f j) = 2 * (∑ i : Fin m, f i) ^ 2 := by
      rw [← Finset.sum_mul]
      have : ∑ i : Fin m, 2 * f i = 2 * ∑ i : Fin m, f i := by rw [← Finset.mul_sum]
      rw [this]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2]
    ring
  linarith

private lemma component_isBounded (U : ↑components) : Bornology.IsBounded U.val := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := (2 : ℝ))).subset (fun z hz => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hM : z ∈ M := component_sub U hz
  exact critical_bound hM 0

private lemma component_diam_ge_quarter_inv_jac (U : ↑components) :
    1 / (4 * jac U) ≤ Metric.diam U.val := by
  have hball : ball (central U).val (1 / (4 * jac U)) ⊆ U.val := (center_estimate U).1
  have hr : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith [jac_pos U])
  set a := (central U).val
  set ρ := 1 / (4 * jac U)
  have h1 : a - ((ρ / 2 : ℝ) : ℂ) ∈ U.val := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : a - ((ρ / 2 : ℝ) : ℂ) - a = -((ρ / 2 : ℝ) : ℂ) := by ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h2 : a + ((ρ / 2 : ℝ) : ℂ) ∈ U.val := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : a + ((ρ / 2 : ℝ) : ℂ) - a = ((ρ / 2 : ℝ) : ℂ) := by ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hdist : dist (a - ((ρ / 2 : ℝ) : ℂ)) (a + ((ρ / 2 : ℝ) : ℂ)) = ρ := by
    rw [dist_eq_norm]
    have hsub : (a - ((ρ / 2 : ℝ) : ℂ)) - (a + ((ρ / 2 : ℝ) : ℂ)) = -((ρ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (component_isBounded U) h1 h2

private lemma infDist_Mc_eq_zero_of_rb {c : ℂ} (hrb : c ∈ remainingBoundary) :
    Metric.infDist c Mᶜ = 0 := by
  have h := hrb.1
  rw [frontier_eq_closure_inter_closure] at h
  exact Metric.infDist_zero_of_mem_closure h.2

private lemma telescoping_dist_le_C0_sum {c : ℂ} {C₀ : ℝ} {m : ℕ}
    (V : Fin (m + 1) → ↑components)
    (hstep : ∀ i : Fin m, dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ≤ C₀) :
    dist c (central (V (Fin.last m))).val - dist c (central (V 0)).val ≤
      C₀ * ∑ i : Fin m, (jac (V i.castSucc))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let V' : Fin (m + 1) → ↑components := fun i => V i.castSucc
    have hih := ih V' (fun i => by
      have h := hstep i.castSucc
      simpa [V', Fin.castSucc_succ] using h)
    have hlast_step : dist (central (V (Fin.last (m + 1)))).val (central (V (Fin.last m).castSucc)).val ≤
        C₀ * (jac (V (Fin.last m).castSucc))⁻¹ := by
      have h1 := hstep (Fin.last m)
      have h2 : dist (central (V (Fin.last m).succ)).val (central (V (Fin.last m).castSucc)).val ≤
          C₀ / jac (V (Fin.last m).castSucc) :=
        (le_div_iff₀ (jac_pos _)).mpr h1
      rw [div_eq_mul_inv] at h2
      simpa [Fin.succ_last] using h2
    have htri := dist_triangle c (central (V (Fin.last m).castSucc)).val (central (V (Fin.last (m + 1)))).val
    rw [dist_comm (central (V (Fin.last m).castSucc)).val (central (V (Fin.last (m + 1)))).val] at htri
    rw [Fin.sum_univ_castSucc, mul_add]
    have hV'0 : V' 0 = V 0 := rfl
    have hV'last : V' (Fin.last m) = V (Fin.last m).castSucc := rfl
    rw [hV'0, hV'last] at hih
    linarith

private lemma telescoping_dist_le_sum_steps {c : ℂ} {m : ℕ}
    (V : Fin (m + 1) → ↑components) :
    dist c (central (V (Fin.last m))).val - dist c (central (V 0)).val ≤
      ∑ i : Fin m, dist (central (V i.succ)).val (central (V i.castSucc)).val := by
  induction m with
  | zero => simp
  | succ m ih =>
    let V' : Fin (m + 1) → ↑components := fun i => V i.castSucc
    have hih := ih V'
    rw [Fin.sum_univ_castSucc]
    have htri := dist_triangle c (central (V (Fin.last m).castSucc)).val
      (central (V (Fin.last (m + 1)))).val
    rw [dist_comm (central (V (Fin.last m).castSucc)).val
      (central (V (Fin.last (m + 1)))).val] at htri
    have hsub : ∑ i : Fin m, dist (central (V' i.succ)).val (central (V' i.castSucc)).val =
        ∑ i : Fin m, dist (central (V i.castSucc.succ)).val (central (V i.castSucc.castSucc)).val :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hsub] at hih
    have hV'0 : V' 0 = V 0 := rfl
    have hV'last : V' (Fin.last m) = V (Fin.last m).castSucc := rfl
    rw [hV'0, hV'last] at hih
    rw [Fin.succ_last]
    linarith

/-- Original Theorem 1 (All-Scales Dyadic Annulus Koebe Chains on `remainingBoundary`):
On `c ∈ remainingBoundary` with `¬Ample c ∧ ¬HasFixedScalePeer c` and any `H k` with
`dist c (central (H k)) → 0`, there exists a uniform `C₀ ≥ 1` such that for every `K ≥ 4`,
there exists `δ₁ > 0` such that EVERY dyadic scale `0 < r` with `2 * r < δ₁` contains a
strictly-descending `[1/4, C₀]` microscopic chain `V : Fin (m + 1) → ↑components` (`1 ≤ m`)
strictly inside `[r / 2, 2 * r]` with `K ≤ 4 * (m : ℝ)` and
`r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹`. -/
public theorem remainingBoundary_dyadic_annulus_koebe_chain
    {c : ℂ} (hrb : c ∈ remainingBoundary) (hna : ¬Ample c) (hno : ¬HasFixedScalePeer c)
    {H : ℕ → ↑components}
    (hdist : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ K : ℝ, 4 ≤ K →
        ∃ δ₁ : ℝ, 0 < δ₁ ∧
          ∀ r : ℝ, 0 < r → 2 * r < δ₁ →
            ∃ (m : ℕ) (V : Fin (m + 1) → ↑components),
              1 ≤ m ∧
              K ≤ 4 * (m : ℝ) ∧
              (∀ i : Fin (m + 1), r / 2 ≤ dist c (central (V i)).val ∧ dist c (central (V i)).val ≤ 2 * r) ∧
              (∀ i : Fin m, period (V i.succ) < period (V i.castSucc)) ∧
              (∀ i : Fin m,
                1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ∧
                dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ≤ C₀) ∧
              (∀ i : Fin m, jac (V i.castSucc) < 4 * C₀ * jac (V i.succ)) ∧
              r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ := by
  obtain ⟨C₀, hC₀, hmand⟩ :=
    not_ample_not_peer_mandatory_shell_escape_chain (Or.inl hrb) hna hno
  have hinf0 : Metric.infDist c Mᶜ = 0 := infDist_Mc_eq_zero_of_rb hrb
  refine ⟨C₀, hC₀, fun K hK => ?_⟩
  obtain ⟨δ₁, hδ₁, hchain⟩ := hmand K (by linarith)
  refine ⟨δ₁, hδ₁, fun r hr h2r => ?_⟩
  have hsmall : ∀ᶠ k in atTop, dist c (central (H k)).val < r / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdist) (r / 2) (half_pos hr)
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
  obtain ⟨k, hk_small⟩ := hsmall.exists
  have hHk_in : dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁ := by
    rw [hinf0, zero_add]; linarith
  obtain ⟨t, U, ht1, hU0, hU_out, _, hU_in, hU_per, hU_lock, hU_jac, hU_rel, _⟩ :=
    hchain (H k) hHk_in
  rw [hinf0, zero_add] at hU_out hU_in
  have h1K_le : 1 + 1 / K ≤ 5 / 4 := by
    have : 1 / K ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hK
    linarith
  have hex_b : ∃ j : ℕ, ∃ hj : j < t + 1, 3 * r / 2 ≤ dist c (central (U ⟨j, hj⟩)).val :=
    ⟨t, Nat.lt_succ_self t, by
      have hlast : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)) = Fin.last t := rfl
      rw [hlast]; linarith⟩
  classical
  let b : ℕ := Nat.find hex_b
  obtain ⟨hb_lt, hb_ge⟩ := Nat.find_spec hex_b
  have hb_pos : 0 < b := by
    by_contra h0b
    have hb0 : b = 0 := Nat.eq_zero_of_not_pos h0b
    have hEq : U ⟨b, hb_lt⟩ = H k := by
      have : (⟨b, hb_lt⟩ : Fin (t + 1)) = 0 := Fin.ext hb0
      rw [this, hU0]
    rw [hEq] at hb_ge
    linarith
  have hb_prev_lt : dist c (central (U ⟨b - 1, by omega⟩)).val < 3 * r / 2 := by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex_b (show b - 1 < b by omega) ⟨by omega, hge⟩
  have hb_le_2r : dist c (central (U ⟨b, hb_lt⟩)).val ≤ 2 * r := by
    let jb : Fin t := ⟨b - 1, by omega⟩
    have hEq : jb.succ = ⟨b, hb_lt⟩ := Fin.ext (by simp [jb]; omega)
    have htri := dist_triangle c (central (U jb.castSucc)).val (central (U jb.succ)).val
    rw [dist_comm (central (U jb.castSucc)).val (central (U jb.succ)).val] at htri
    have hstep1 : dist c (central (U jb.succ)).val ≤ (1 + 1 / K) * dist c (central (U jb.castSucc)).val := by
      have hrjb := hU_rel jb
      linarith
    have hjb_eq : U jb.castSucc = U ⟨b - 1, by omega⟩ := rfl
    rw [hEq, hjb_eq] at hstep1
    have hnn : 0 ≤ dist c (central (U ⟨b - 1, by omega⟩)).val := dist_nonneg
    nlinarith
  let S : Finset ℕ := (Finset.range b).filter fun j =>
    ∃ hj : j < t + 1, dist c (central (U ⟨j, hj⟩)).val < r
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hb_pos, Nat.zero_lt_succ t, ?_⟩
    have hEq : U ⟨0, Nat.zero_lt_succ t⟩ = H k := hU0
    rw [hEq]; linarith
  let a : ℕ := S.max' ⟨0, h0S⟩
  have ha_mem : a ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have ha_lt_b : a < b := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
  obtain ⟨ha_lt, ha_lt_r⟩ := (Finset.mem_filter.mp ha_mem).2
  have ha_succ_ge_r : r ≤ dist c (central (U ⟨a + 1, by omega⟩)).val := by
    by_cases hab1 : a + 1 = b
    · have hEq : (⟨a + 1, by omega⟩ : Fin (t + 1)) = ⟨b, hb_lt⟩ := Fin.ext hab1
      rw [hEq]; linarith
    · by_contra hlt
      push Not at hlt
      have hmem : a + 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, hlt⟩
      have hle := Finset.le_max' S (a + 1) hmem
      omega
  have ha_ge_half_r : r / 2 ≤ dist c (central (U ⟨a, ha_lt⟩)).val := by
    let ja : Fin t := ⟨a, by omega⟩
    have hEq : ja.succ = ⟨a + 1, by omega⟩ := Fin.ext (by simp [ja])
    have htri := dist_triangle c (central (U ja.castSucc)).val (central (U ja.succ)).val
    rw [dist_comm (central (U ja.castSucc)).val (central (U ja.succ)).val] at htri
    have hstep1 : dist c (central (U ja.succ)).val ≤ (1 + 1 / K) * dist c (central (U ja.castSucc)).val := by
      have hrja := hU_rel ja
      linarith
    have hja_eq : U ja.castSucc = U ⟨a, ha_lt⟩ := rfl
    rw [hEq, hja_eq] at hstep1
    have hnn : 0 ≤ dist c (central (U ⟨a, ha_lt⟩)).val := dist_nonneg
    nlinarith
  let m : ℕ := b - a
  have hm1 : 1 ≤ m := by omega
  let V : Fin (m + 1) → ↑components := fun i => U ⟨a + i.val, by omega⟩
  have hV_ann : ∀ i : Fin (m + 1), r / 2 ≤ dist c (central (V i)).val ∧ dist c (central (V i)).val ≤ 2 * r := by
    intro i
    by_cases hi0 : i.val = 0
    · have hEq : V i = U ⟨a, ha_lt⟩ := by
        dsimp only [V]; congr 1; exact Fin.ext (by simp [hi0])
      rw [hEq]; exact ⟨ha_ge_half_r, by linarith⟩
    · by_cases him : i.val = m
      · have hEq : V i = U ⟨b, hb_lt⟩ := by
          dsimp only [V]; congr 1; exact Fin.ext (by simp [him, m]; omega)
        rw [hEq]; exact ⟨by linarith, hb_le_2r⟩
      · have hge_r : r ≤ dist c (central (V i)).val := by
          by_contra hlt
          push Not at hlt
          have hmem : a + i.val ∈ S := by
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega, hlt⟩
          have hle := Finset.le_max' S (a + i.val) hmem
          omega
        have hlt_32 : dist c (central (V i)).val < 3 * r / 2 := by
          by_contra hge
          push Not at hge
          exact Nat.find_min hex_b (show a + i.val < b by omega) ⟨by omega, hge⟩
        exact ⟨by linarith, by linarith⟩
  have hV_per : ∀ i : Fin m, period (V i.succ) < period (V i.castSucc) := by
    intro i
    let j : Fin t := ⟨a + i.val, by omega⟩
    have h1 : V i.succ = U j.succ := by
      simp [V, j, Nat.add_assoc]
    have h2 : V i.castSucc = U j.castSucc := rfl
    rw [h1, h2]; exact hU_per j
  have hV_lock : ∀ i : Fin m,
      1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ∧
      dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc) ≤ C₀ := by
    intro i
    let j : Fin t := ⟨a + i.val, by omega⟩
    have h1 : V i.succ = U j.succ := by
      simp [V, j, Nat.add_assoc]
    have h2 : V i.castSucc = U j.castSucc := rfl
    rw [h1, h2]; exact hU_lock j
  have hV_jac : ∀ i : Fin m, jac (V i.castSucc) < 4 * C₀ * jac (V i.succ) := by
    intro i
    let j : Fin t := ⟨a + i.val, by omega⟩
    have h1 : V i.succ = U j.succ := by
      simp [V, j, Nat.add_assoc]
    have h2 : V i.castSucc = U j.castSucc := rfl
    rw [h1, h2]; exact hU_jac j
  have hV_sum : r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ := by
    have htel := telescoping_dist_le_C0_sum (c := c) V (fun i => (hV_lock i).2)
    have hV0 : V 0 = U ⟨a, ha_lt⟩ := by simp [V]
    have hVlast : V (Fin.last m) = U ⟨b, hb_lt⟩ := by
      dsimp only [V]; congr 1; exact Fin.ext (by dsimp [m]; omega)
    rw [hV0, hVlast] at htel
    rw [div_le_iff₀ (by positivity : 0 < 2 * C₀)]
    linarith
  have hK_le : K ≤ 4 * (m : ℝ) := by
    have hstep_rel : ∀ i : Fin m,
        dist (central (V i.succ)).val (central (V i.castSucc)).val ≤ (2 * r) / K := by
      intro i
      let j : Fin t := ⟨a + i.val, by omega⟩
      have h1 : V i.succ = U j.succ := by
        simp [V, j, Nat.add_assoc]
      have h2 : V i.castSucc = U j.castSucc := rfl
      rw [h1, h2]
      have hrj := hU_rel j
      have hle2r : dist c (central (U j.castSucc)).val ≤ 2 * r := (hV_ann i.castSucc).2
      have hKpos : 0 < K := by linarith
      calc dist (central (U j.succ)).val (central (U j.castSucc)).val
          ≤ (1 / K) * dist c (central (U j.castSucc)).val := hrj
        _ ≤ (1 / K) * (2 * r) := mul_le_mul_of_nonneg_left hle2r (by positivity)
        _ = (2 * r) / K := by ring
    have htel_m : dist c (central (V (Fin.last m))).val - dist c (central (V 0)).val ≤
        (m : ℝ) * ((2 * r) / K) := by
      have hsum_step := telescoping_dist_le_sum_steps (c := c) V
      have hsum_le : ∑ i : Fin m, dist (central (V i.succ)).val (central (V i.castSucc)).val ≤
          ∑ _i : Fin m, (2 * r) / K := Finset.sum_le_sum fun i _ => hstep_rel i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      exact hsum_step.trans hsum_le
    have hV0 : V 0 = U ⟨a, ha_lt⟩ := by simp [V]
    have hVlast : V (Fin.last m) = U ⟨b, hb_lt⟩ := by
      dsimp only [V]; congr 1; exact Fin.ext (by dsimp [m]; omega)
    rw [hV0, hVlast] at htel_m
    have hdiff : r / 2 ≤ (m : ℝ) * ((2 * r) / K) := by linarith
    have hKpos : 0 < K := by linarith
    have h1 : (r / 2) * K ≤ (m : ℝ) * (2 * r) := by
      have := mul_le_mul_of_nonneg_right hdiff hKpos.le
      have hsimp : (m : ℝ) * (2 * r / K) * K = (m : ℝ) * (2 * r) := by field_simp [hKpos.ne']
      linarith
    nlinarith
  exact ⟨m, V, hm1, hK_le, hV_ann, hV_per, hV_lock, hV_jac, hV_sum⟩

/-- Original Theorem 2 (Quantitative Diameter, Cauchy–Schwarz Area, and Pigeonhole Score Bounds):
Given any chain `V : Fin (m + 1) → ↑components` (`1 ≤ m`) with `dist c (central (V i)) ≤ 2 * r`
and `r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹`:
1. **Total diameter:** `r / (8 * C₀) ≤ ∑ i : Fin m, Metric.diam (V i.castSucc).val`;
2. **Cauchy–Schwarz total area:**
   `π * r ^ 2 / (4 * C₀ ^ 2 * (m : ℝ)) ≤ ∑ i : Fin m, volume.real (V i.castSucc).val`;
3. **Pigeonhole maximal-element conformal radius & score:**
   `∃ i₀ : Fin m, r / (2 * C₀ * (m : ℝ)) ≤ (jac (V i₀.castSucc))⁻¹ ∧ score c (V i₀.castSucc) ≤ 16 * C₀ ^ 2 * (m : ℝ) ^ 2`. -/
public theorem dyadic_koebe_chain_diameter_and_cauchy_schwarz_area
    {c : ℂ} {C₀ r : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r)
    {m : ℕ} (hm : 1 ≤ m) (V : Fin (m + 1) → ↑components)
    (hdist_hi : ∀ i : Fin m, dist c (central (V i.castSucc)).val ≤ 2 * r)
    (hsum : r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹) :
    r / (8 * C₀) ≤ ∑ i : Fin m, Metric.diam (V i.castSucc).val ∧
    π * r ^ 2 / (4 * C₀ ^ 2 * (m : ℝ)) ≤ ∑ i : Fin m, volume.real (V i.castSucc).val ∧
    ∃ i₀ : Fin m,
      r / (2 * C₀ * (m : ℝ)) ≤ (jac (V i₀.castSucc))⁻¹ ∧
      score c (V i₀.castSucc) ≤ 16 * C₀ ^ 2 * (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hdiam : r / (8 * C₀) ≤ ∑ i : Fin m, Metric.diam (V i.castSucc).val := by
    have h1 : (1 / 4 : ℝ) * ∑ i : Fin m, (jac (V i.castSucc))⁻¹ ≤
        ∑ i : Fin m, Metric.diam (V i.castSucc).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdi := component_diam_ge_quarter_inv_jac (V i.castSucc)
      have heq : (1 / 4 : ℝ) * (jac (V i.castSucc))⁻¹ = 1 / (4 * jac (V i.castSucc)) := by
        field_simp [(jac_pos _).ne']
      linarith
    have h2 : r / (8 * C₀) = (1 / 4 : ℝ) * (r / (2 * C₀)) := by ring
    have h3 : (1 / 4 : ℝ) * (r / (2 * C₀)) ≤ (1 / 4 : ℝ) * ∑ i : Fin m, (jac (V i.castSucc))⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    linarith
  have harea : π * r ^ 2 / (4 * C₀ ^ 2 * (m : ℝ)) ≤ ∑ i : Fin m, volume.real (V i.castSucc).val := by
    have hcs : (∑ i : Fin m, (jac (V i.castSucc))⁻¹) ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2 :=
      sq_sum_le_card_mul_sum_sq_fin (fun i => (jac (V i.castSucc))⁻¹)
    have hsq_lo : (r / (2 * C₀)) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2 := by
      have h0 : 0 ≤ r / (2 * C₀) := by positivity
      exact (pow_le_pow_left₀ h0 hsum 2).trans hcs
    have hpi_sum : π * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2 ≤
        ∑ i : Fin m, volume.real (V i.castSucc).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hce := (center_estimate (V i.castSucc)).2
      have hjac : 0 < jac (V i.castSucc) := jac_pos _
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hjac 2)]
      linarith
    rw [div_le_iff₀ (by positivity : 0 < 4 * C₀ ^ 2 * (m : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hsq_lo Real.pi_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hpi_sum hm_pos.le
    have h4C : 0 < 4 * C₀ ^ 2 := by positivity
    have h5 : π * r ^ 2 ≤ (4 * C₀ ^ 2) * (π * ((m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2)) := by
      have h6 : π * r ^ 2 = 4 * C₀ ^ 2 * (π * (r / (2 * C₀)) ^ 2) := by
        field_simp [hC₀.ne']; ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left hmul h4C.le
    have h7 : π * ((m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2) =
        (m : ℝ) * (π * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2) := by ring
    rw [h7] at h5
    have h8 : (4 * C₀ ^ 2) * ((m : ℝ) * (π * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹) ^ 2)) ≤
        (4 * C₀ ^ 2) * ((m : ℝ) * ∑ i : Fin m, volume.real (V i.castSucc).val) :=
      mul_le_mul_of_nonneg_left hmul2 h4C.le
    linarith
  have hpig : ∃ i₀ : Fin m,
      r / (2 * C₀ * (m : ℝ)) ≤ (jac (V i₀.castSucc))⁻¹ ∧
      score c (V i₀.castSucc) ≤ 16 * C₀ ^ 2 * (m : ℝ) ^ 2 := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun i => (jac (V i.castSucc))⁻¹) hne
    have hsum_le : ∑ i : Fin m, (jac (V i.castSucc))⁻¹ ≤ (m : ℝ) * (jac (V i₀.castSucc))⁻¹ := by
      calc ∑ i : Fin m, (jac (V i.castSucc))⁻¹
          ≤ ∑ _i : Fin m, (jac (V i₀.castSucc))⁻¹ :=
            Finset.sum_le_sum fun i _ => hi₀_max i (Finset.mem_univ i)
        _ = (m : ℝ) * (jac (V i₀.castSucc))⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinv_ge : r / (2 * C₀ * (m : ℝ)) ≤ (jac (V i₀.castSucc))⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : r / (2 * C₀) ≤ (m : ℝ) * (jac (V i₀.castSucc))⁻¹ := hsum.trans hsum_le
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * C₀)).mp h1
      linarith
    have hjac_le : jac (V i₀.castSucc) ≤ 2 * C₀ * (m : ℝ) / r := by
      have hjac_pos : 0 < jac (V i₀.castSucc) := jac_pos _
      rw [le_div_iff₀ hr]
      have h1 := mul_le_mul_of_nonneg_right hinv_ge hjac_pos.le
      rw [inv_mul_cancel₀ hjac_pos.ne'] at h1
      have h2 : r / (2 * C₀ * (m : ℝ)) * jac (V i₀.castSucc) =
          r * jac (V i₀.castSucc) / (2 * C₀ * (m : ℝ)) := by ring
      rw [h2, div_le_iff₀ (by positivity)] at h1
      linarith
    have hdj_le : dist c (central (V i₀.castSucc)).val * jac (V i₀.castSucc) ≤ 4 * C₀ * (m : ℝ) := by
      calc dist c (central (V i₀.castSucc)).val * jac (V i₀.castSucc)
          ≤ (2 * r) * (2 * C₀ * (m : ℝ) / r) :=
            mul_le_mul (hdist_hi i₀) hjac_le (jac_pos _).le (by positivity)
        _ = 4 * C₀ * (m : ℝ) := by field_simp [hr.ne']; ring
    have hsc_le : score c (V i₀.castSucc) ≤ 16 * C₀ ^ 2 * (m : ℝ) ^ 2 := by
      have hsc_eq : score c (V i₀.castSucc) =
          (dist c (central (V i₀.castSucc)).val * jac (V i₀.castSucc)) ^ 2 := rfl
      rw [hsc_eq]
      have h0 : 0 ≤ dist c (central (V i₀.castSucc)).val * jac (V i₀.castSucc) :=
        mul_nonneg dist_nonneg (jac_pos _).le
      have hsq := pow_le_pow_left₀ h0 hdj_le 2
      linarith
    exact ⟨i₀, hinv_ge, hsc_le⟩
  exact ⟨hdiam, harea, hpig⟩

/-- Original Theorem 3 (Front A on `Periods.hidden` — Quantitative Shell Koebe Chains):
On `c ∈ Periods.hidden` (`R₀ = infDist c Mᶜ > 0`) with `¬Ample c ∧ ¬HasFixedScalePeer c` and
`dist c (central (H k)) → R₀`, for every `K ≥ 2` there exist `C₀ ≥ 1`, `δ₁ > 0`, and escape
chains `(t k, U k)` starting at `H k` such that eventually:
1. `δ₁ / (2 * C₀) ≤ ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹`;
2. `δ₁ / (8 * C₀) ≤ ∑ i : Fin (t k), Metric.diam (U k i.castSucc).val`;
3. `π * δ₁ ^ 2 / (4 * C₀ ^ 2 * (t k : ℝ)) ≤ ∑ i : Fin (t k), volume.real (U k i.castSucc).val`;
4. `K * δ₁ / (2 * (Metric.infDist c Mᶜ + δ₁)) ≤ (t k : ℝ)`. -/
public theorem hidden_shell_koebe_chain_conformal_and_area_bounds
    {c : ℂ} (hh : c ∈ Periods.hidden) (hna : ¬Ample c) (hno : ¬HasFixedScalePeer c)
    {H : ℕ → ↑components}
    (hdist : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ))) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ K : ℝ, 2 ≤ K →
        ∃ δ₁ : ℝ, 0 < δ₁ ∧
          ∃ (t : ℕ → ℕ) (U : ∀ k : ℕ, Fin (t k + 1) → ↑components),
            ∀ᶠ k in atTop,
              1 ≤ t k ∧
              U k 0 = H k ∧
              δ₁ / (2 * C₀) ≤ ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹ ∧
              δ₁ / (8 * C₀) ≤ ∑ i : Fin (t k), Metric.diam (U k i.castSucc).val ∧
              π * δ₁ ^ 2 / (4 * C₀ ^ 2 * (t k : ℝ)) ≤
                ∑ i : Fin (t k), volume.real (U k i.castSucc).val ∧
              K * δ₁ / (2 * (Metric.infDist c Mᶜ + δ₁)) ≤ (t k : ℝ) := by
  obtain ⟨C₀, hC₀, hmand⟩ :=
    not_ample_not_peer_mandatory_shell_escape_chain (Or.inr hh) hna hno
  have hR₀ : 0 < Metric.infDist c Mᶜ := (hidden_maximal_ball_subset_hidden_and_zero_free hh).1
  refine ⟨C₀, hC₀, fun K hK => ?_⟩
  obtain ⟨δ₁, hδ₁, hchain⟩ := hmand K hK
  have hclose : ∀ᶠ k in atTop, dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁ / 2 :=
    hdist.eventually (gt_mem_nhds (by linarith))
  have hex : ∀ k : ℕ, ∃ (tk : ℕ) (Uk : Fin (tk + 1) → ↑components),
      dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁ →
        1 ≤ tk ∧
        Uk 0 = H k ∧
        Metric.infDist c Mᶜ + δ₁ ≤ dist c (central (Uk (Fin.last tk))).val ∧
        (∀ i : Fin tk, dist c (central (Uk i.castSucc)).val < Metric.infDist c Mᶜ + δ₁) ∧
        (∀ i : Fin tk, dist (central (Uk i.succ)).val (central (Uk i.castSucc)).val ≤
          (1 / K) * dist c (central (Uk i.castSucc)).val) ∧
        Metric.infDist c Mᶜ + δ₁ - dist c (central (H k)).val ≤
          C₀ * ∑ i : Fin tk, (jac (Uk i.castSucc))⁻¹ := by
    intro k
    by_cases hk : dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁
    · obtain ⟨tk, Uk, h1, h0, hout, _, hin, _, _, _, hrel, hsum⟩ := hchain (H k) hk
      exact ⟨tk, Uk, fun _ => ⟨h1, h0, hout, hin, hrel, hsum⟩⟩
    · exact ⟨0, fun _ => H k, fun hlt => absurd hlt hk⟩
  choose t U hU using hex
  refine ⟨δ₁, hδ₁, t, U, ?_⟩
  filter_upwards [hclose] with k hck
  have hkin : dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁ := by linarith
  obtain ⟨ht1, h0, hout, hin, hrel, hsum⟩ := hU k hkin
  have hsum_lo : δ₁ / (2 * C₀) ≤ ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * C₀)]
    linarith
  have hdiam : δ₁ / (8 * C₀) ≤ ∑ i : Fin (t k), Metric.diam (U k i.castSucc).val := by
    have h1 : (1 / 4 : ℝ) * ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹ ≤
        ∑ i : Fin (t k), Metric.diam (U k i.castSucc).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdi := component_diam_ge_quarter_inv_jac (U k i.castSucc)
      have heq : (1 / 4 : ℝ) * (jac (U k i.castSucc))⁻¹ = 1 / (4 * jac (U k i.castSucc)) := by
        field_simp [(jac_pos _).ne']
      linarith
    have h2 : δ₁ / (8 * C₀) = (1 / 4 : ℝ) * (δ₁ / (2 * C₀)) := by ring
    have h3 : (1 / 4 : ℝ) * (δ₁ / (2 * C₀)) ≤ (1 / 4 : ℝ) * ∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹ :=
      mul_le_mul_of_nonneg_left hsum_lo (by norm_num)
    linarith
  have harea : π * δ₁ ^ 2 / (4 * C₀ ^ 2 * (t k : ℝ)) ≤
      ∑ i : Fin (t k), volume.real (U k i.castSucc).val := by
    have htk_pos : (0 : ℝ) < (t k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht1)
    have hcs : (∑ i : Fin (t k), (jac (U k i.castSucc))⁻¹) ^ 2 ≤
        (t k : ℝ) * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2 :=
      sq_sum_le_card_mul_sum_sq_fin (fun i => (jac (U k i.castSucc))⁻¹)
    have hsq_lo : (δ₁ / (2 * C₀)) ^ 2 ≤ (t k : ℝ) * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hsum_lo 2).trans hcs
    have hpi_sum : π * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2 ≤
        ∑ i : Fin (t k), volume.real (U k i.castSucc).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hce := (center_estimate (U k i.castSucc)).2
      have hjac : 0 < jac (U k i.castSucc) := jac_pos _
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hjac 2)]
      linarith
    rw [div_le_iff₀ (by positivity : 0 < 4 * C₀ ^ 2 * (t k : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hsq_lo Real.pi_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hpi_sum htk_pos.le
    have h4C : 0 < 4 * C₀ ^ 2 := by positivity
    have h5 : π * δ₁ ^ 2 ≤ (4 * C₀ ^ 2) * (π * ((t k : ℝ) * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2)) := by
      have h6 : π * δ₁ ^ 2 = 4 * C₀ ^ 2 * (π * (δ₁ / (2 * C₀)) ^ 2) := by
        field_simp [(by linarith : C₀ ≠ 0)]; ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left hmul h4C.le
    have h7 : π * ((t k : ℝ) * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2) =
        (t k : ℝ) * (π * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2) := by ring
    rw [h7] at h5
    have h8 : (4 * C₀ ^ 2) * ((t k : ℝ) * (π * ∑ i : Fin (t k), ((jac (U k i.castSucc))⁻¹) ^ 2)) ≤
        (4 * C₀ ^ 2) * ((t k : ℝ) * ∑ i : Fin (t k), volume.real (U k i.castSucc).val) :=
      mul_le_mul_of_nonneg_left hmul2 h4C.le
    linarith
  have htk_lo : K * δ₁ / (2 * (Metric.infDist c Mᶜ + δ₁)) ≤ (t k : ℝ) := by
    have hsum_step := telescoping_dist_le_sum_steps (c := c) (U k)
    have hstep_bd : ∀ i : Fin (t k),
        dist (central (U k i.succ)).val (central (U k i.castSucc)).val ≤
          (Metric.infDist c Mᶜ + δ₁) / K := by
      intro i
      calc dist (central (U k i.succ)).val (central (U k i.castSucc)).val
          ≤ (1 / K) * dist c (central (U k i.castSucc)).val := hrel i
        _ ≤ (1 / K) * (Metric.infDist c Mᶜ + δ₁) :=
            mul_le_mul_of_nonneg_left (hin i).le (by positivity)
        _ = (Metric.infDist c Mᶜ + δ₁) / K := by ring
    have hsum_le : ∑ i : Fin (t k), dist (central (U k i.succ)).val (central (U k i.castSucc)).val ≤
        (t k : ℝ) * ((Metric.infDist c Mᶜ + δ₁) / K) := by
      calc ∑ i : Fin (t k), dist (central (U k i.succ)).val (central (U k i.castSucc)).val
          ≤ ∑ _i : Fin (t k), (Metric.infDist c Mᶜ + δ₁) / K :=
            Finset.sum_le_sum fun i _ => hstep_bd i
        _ = (t k : ℝ) * ((Metric.infDist c Mᶜ + δ₁) / K) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h0] at hsum_step
    have hdiff : δ₁ / 2 ≤ (t k : ℝ) * ((Metric.infDist c Mᶜ + δ₁) / K) := by linarith
    have hKpos : 0 < K := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hdiff hKpos.le
    have hsimp : (t k : ℝ) * ((Metric.infDist c Mᶜ + δ₁) / K) * K =
        (t k : ℝ) * (Metric.infDist c Mᶜ + δ₁) := by field_simp [hKpos.ne']
    linarith
  exact ⟨ht1, h0, hsum_lo, hdiam, harea, htk_lo⟩

/-- Original Theorem 4 (Front B — Sharp Asymptotic Peer Isolation of Doubling Satellites on `HasFixedScalePeer c`):
On `HasFixedScalePeer c`, there exist `U, D : ℕ → ↑components` with `period (D k) = 2 * period (U k)`
such that for EVERY `M > 0`, eventually for all `k`, EVERY hyperbolic component `W ≠ U k` with
`period W ≤ period (U k)` satisfies:
- `M * dist (central (D k)) (central (U k)) < dist (central W) (central (D k))`, and
- `M / jac (U k) < dist (central W) (central (D k))`. -/
public theorem hasFixedScalePeer_satellite_sharp_peer_isolation
    {c : ℂ} (hpeer : HasFixedScalePeer c) :
    ∃ (U D : ℕ → ↑components),
      (∀ᶠ k in atTop, period (D k) = 2 * period (U k)) ∧
      (∀ᶠ k in atTop,
        1 / 4 ≤ dist (central (D k)).val (central (U k)).val * jac (U k) ∧
        dist (central (D k)).val (central (U k)).val * jac (U k) < Double.cost + 1) ∧
      ∀ M : ℝ, 0 < M →
        ∀ᶠ k in atTop, ∀ W : ↑components,
          period W ≤ period (U k) → W ≠ U k →
          M * dist (central (D k)).val (central (U k)).val <
            dist (central W).val (central (D k)).val ∧
          M / jac (U k) < dist (central W).val (central (D k)).val := by
  obtain ⟨U, D, r, hwin, hrjac, _, _, _, _, _, hD_pack, _⟩ := hpeer
  have h4r_jac : Tendsto (fun k => 4 * r k * jac (U k)) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) hrjac).congr fun k => by ring
  refine ⟨U, D, hD_pack.mono (fun _ h => h.1), hD_pack.mono (fun _ h => ⟨h.2.1, h.2.2.1⟩), ?_⟩
  intro M hM
  let B : ℝ := max (M * (Double.cost + 1)) (max M (Double.cost + 1))
  filter_upwards [hwin, hD_pack, h4r_jac.eventually (eventually_gt_atTop B)] with k hwk hDk hlg
  intro W hWper hWne
  have hjacU : 0 < jac (U k) := jac_pos (U k)
  have hDU_lt : dist (central (D k)).val (central (U k)).val < 4 * r k := by
    have hB_ge : Double.cost + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : dist (central (D k)).val (central (U k)).val * jac (U k) < 4 * r k * jac (U k) :=
      lt_of_lt_of_le hDk.2.2.1 (hB_ge.trans hlg.le)
    exact lt_of_mul_lt_mul_right h1 hjacU.le
  have hW_far : 4 * r k ≤ dist (central W).val (central (D k)).val := by
    by_contra hlt
    push Not at hlt
    have hW_in8 : (central W).val ∈ ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball]
      have htri := dist_triangle (central W).val (central (D k)).val (central (U k)).val
      linarith
    rcases lt_or_eq_of_le hWper with hltp | heqp
    · have hcl0 : clear (central (U k)).val (8 * r k) (period (U k) - 1 - 0) := by
        simpa [Nat.sub_zero] using hwk.free
      have hge := Ramified.smaller_dist_offset hcl0 (by omega : period W + 0 < period (U k))
      exact (Metric.mem_ball.mp hW_in8).not_ge hge
    · have hcritW : critical (period (U k) - 1) (central W).val = 0 := by
        rw [← heqp]
        exact (central_hit W).hit
      have hEq := hwk.only (central W).val hW_in8 hcritW
      have hcomp_eq : W = U k := by
        by_contra hne
        have hsep := (distinct_components_center_separation hne).1
        rw [hEq, dist_self] at hsep
        have h1 : 0 < 1 / (4 * jac (U k)) := div_pos one_pos (by linarith)
        have h2 : 0 < 1 / (4 * jac W) := div_pos one_pos (by linarith [jac_pos W])
        linarith
      exact hWne hcomp_eq
  have hM_div : M / jac (U k) < 4 * r k := by
    have hB_ge : M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_lt_iff₀ hjacU]
    exact lt_of_le_of_lt hB_ge hlg
  have hM_DU : M * dist (central (D k)).val (central (U k)).val < 4 * r k := by
    have hB_ge : M * (Double.cost + 1) ≤ B := le_max_left _ _
    have h1 : (M * dist (central (D k)).val (central (U k)).val) * jac (U k) < (4 * r k) * jac (U k) := by
      calc (M * dist (central (D k)).val (central (U k)).val) * jac (U k)
          = M * (dist (central (D k)).val (central (U k)).val * jac (U k)) := by ring
        _ < M * (Double.cost + 1) := mul_lt_mul_of_pos_left hDk.2.2.1 hM
        _ ≤ B := hB_ge
        _ < 4 * r k * jac (U k) := hlg
    exact lt_of_mul_lt_mul_right h1 hjacU.le
  exact ⟨lt_of_lt_of_le hM_DU hW_far, lt_of_lt_of_le hM_div hW_far⟩

/-- Original Theorem 5 (Sharpened 4-Cell Master Dichotomy with All-Scales Dyadic Koebe Chains):
1. Every `c ∈ remainingBoundary` with `InfiniteReturns c ∧ ¬Ample c ∧ FullPull.PersistentPairs c`
   unconditionally satisfies
   `HasFixedScalePeer c ∨ (UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧ DyadicKoebeChain c)`.
2. `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` holds if and only if:
   - on `remainingBoundary`, `HasFixedScalePeer` and `UniformMicroscopicCascade ∧ MandatoryShellEscape ∧ DyadicKoebeChain`
     both have measure zero; and
   - on `Periods.hidden`, `HasFixedScalePeer` and `UniformMicroscopicCascade ∧ MandatoryShellEscape`
     both have measure zero. -/
public theorem persistentPairs_dyadic_koebe_chain_dichotomy :
    (∀ {c : ℂ}, c ∈ remainingBoundary → InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨
        (UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧ DyadicKoebeChain c)) ∧
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧ DyadicKoebeChain c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0) := by
  have hdyad_of : ∀ {c : ℂ}, c ∈ remainingBoundary → ¬Ample c → ¬HasFixedScalePeer c →
      UniformMicroscopicCascade c → DyadicKoebeChain c := by
    intro c hrb hna hno hcas
    obtain ⟨_, _, H, _, _, hdistH, _⟩ := hcas
    rw [infDist_Mc_eq_zero_of_rb hrb] at hdistH
    obtain ⟨C₀, hC₀, hsub⟩ := remainingBoundary_dyadic_annulus_koebe_chain hrb hna hno hdistH
    refine ⟨C₀, hC₀, fun K hK => ?_⟩
    obtain ⟨δ₁, hδ₁, hr⟩ := hsub K hK
    refine ⟨δ₁, hδ₁, fun r hr_pos h2r => ?_⟩
    obtain ⟨m, V, hm1, hKm, hVann, hVper, hVlock, hVjac, hVsum⟩ := hr r hr_pos h2r
    obtain ⟨hdiam, harea, _⟩ := dyadic_koebe_chain_diameter_and_cauchy_schwarz_area
      (by linarith : 0 < C₀) hr_pos hm1 V (fun i => (hVann i.castSucc).2) hVsum
    exact ⟨m, V, hm1, hKm, hVann, hVper, hVlock, hVjac, hVsum, hdiam, harea⟩
  have hdich : ∀ {c : ℂ}, c ∈ remainingBoundary → InfiniteReturns c → ¬Ample c → FullPull.PersistentPairs c →
      HasFixedScalePeer c ∨
        (UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧ DyadicKoebeChain c) := by
    intro c hrb hinf hna hpp
    by_cases hp : HasFixedScalePeer c
    · exact Or.inl hp
    · obtain ⟨hcas, hmand⟩ :=
        (persistentPairs_mandatory_escape_dichotomy.1 (Or.inl hrb) hinf hna hpp).resolve_left hp
      exact Or.inr ⟨hcas, hmand, hdyad_of hrb hna hp hcas⟩
  refine ⟨hdich, ?_⟩
  constructor
  · intro hvol
    exact ⟨measure_mono_null (fun _ hx => hx.1) hvol,
           measure_mono_null (fun _ hx => hx.1) hvol,
           measure_mono_null (fun _ hx => hx.1) hvol,
           measure_mono_null (fun _ hx => hx.1) hvol⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [persistentPairs_mandatory_escape_dichotomy.2]
    have hamp_null : volume {c : ℂ | c ∈ M ∧ Ample c} = 0 := ample_null
    refine ⟨h1, ?_, h3, h4⟩
    refine measure_mono_null (fun c hc => ?_)
      (measure_union_null hamp_null (measure_union_null h1 h2))
    by_cases ha : Ample c
    · exact Or.inl ⟨hc.1.exceptional_mem.1, ha⟩
    · by_cases hp : HasFixedScalePeer c
      · exact Or.inr (Or.inl ⟨hc.1, hc.2.1, hp⟩)
      · exact Or.inr (Or.inr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
          hdyad_of hc.2.1 ha hp hc.2.2.1⟩)

end

end MandelbrotArea.QuadTransferDyadicKoebeChainBridge
