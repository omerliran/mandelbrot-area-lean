module

public import MandelbrotArea.QuadTransferFixedScaleZeroOffsetDoublingBridge
public import MandelbrotArea.QuadTransferHiddenMultiplicativeHarnackBridge
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 126: Exact Two-Sided Microscopic Satellite Lock on `FixedScaleDoublingTwin` & Logarithmic Sharpening on `Periods.hidden`

Pass 126 advances BOTH fronts of the proof attack unconditionally:

1. `distinct_components_center_separation`:
   Using `OrbitCover.center_estimate` (`ball (central U) (1/(4*jac U)) ⊆ U`) and
   `components_disjoint`, proves that ANY two distinct hyperbolic components `U ≠ H` satisfy
   `1 / (4 * jac H) + 1 / (4 * jac U) ≤ dist (central U).val (central H).val`
   (in particular `1 / 4 ≤ dist (central U).val (central H).val * jac H`).
2. `fixedScaleDoublingTwin_exact_two_sided_microscopic_satellite_lock`:
   On every `FixedScaleDoublingTwin c` with `InfiniteReturns c`, combines Pass 125's zero-offset
   `Shape.Window (H k) (r k)` (`r k * jac (H k) → ∞`) with `Punctures.Double.witness` and
   Theorem 1 to extract a period-doubling satellite `D k` (`period (D k) = 2 * period (H k)`)
   locked to the **exact two-sided microscopic Jacobian scale**:
   - `1 / 4 ≤ dist (central (D k)).val (central (H k)).val * jac (H k) < Double.cost + 1`,
   - `jac (H k) < 4 * (Double.cost + 1) * jac (D k)`,
   - `(central (D k)).val ∈ ball (central (H k)).val (8 * r k)` (strictly inside `H_k`'s window),
   - `dist (D k, H k) / dist (c, H k) → 0` and `dist (c, D k) → Metric.infDist c Mᶜ`.
3. `fixedScaleDoublingTwin_analytic_branch_microscopic_satellite`:
   Restricts Pass 125's `Marked.Based` model from `δ₀ * dist(c, H_k)` down to the microscopic
   radius `singleCost / jac (H k)` and applies `Ramified.single_double` to extract an analytic-branch
   period-doubling satellite `D'` with `period D' = 2 * period (H k)`,
   `1 / 4 ≤ dist (central D').val (central (H k)).val * jac (H k) < singleCost`,
   `jac (H k) < 4 * singleCost * jac D'`, and `critical (period (H k)) (central D') = f (central D')`.
4. `zero_free_ball_logarithmic_deriv_bound`:
   Formalizes the Schwarz-logarithm derivative and logarithmic Harnack bounds on ANY zero-free
   bounded disk `ball c R₀` (using Pass 124's `zero_free_ball_exists_holomorphic_log` and
   `zero_free_ball_multiplicative_harnack`):
   - `R₀ * ‖deriv f c‖ ≤ 2 * ‖f c‖ * Real.log (T / ‖f c‖)`,
   - `|Real.log (‖f w‖ / ‖f c‖)| ≤ 2 * Real.log (T / ‖f c‖) * (dist c w / R₀) / (1 - dist c w / R₀)`.
5. `hidden_logarithmic_deriv_and_log_disk_harnack_sharpening`:
   Specializes Theorem 4 to `Periods.hidden` (`R₀ := Metric.infDist c Mᶜ > 0`, `T = 2`),
   sharpening Pass 123's `O(√a)` and `O(a^(3/2))` derivative bounds to `O(a log(2/a))` and
   `O(a² log(2/a))`, and upgrading the `[1/4, 9/4]` `O(√a)`-radius Harnack disk to the vastly
   larger logarithmic-radius `[1/2, 2]` disk `dist c w ≤ R₀ / (1 + 2 * log(2/a) / log 2)`.
-/

namespace MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge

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
open MandelbrotArea.QuadTransferFixedScaleZeroOffsetDoublingBridge

/-- Original Theorem 1 (Universal center separation between distinct hyperbolic components):
For any two distinct hyperbolic components `U ≠ H`,
`1 / (4 * jac H) + 1 / (4 * jac U) ≤ dist (central U).val (central H).val`,
and in particular `1 / 4 ≤ dist (central U).val (central H).val * jac H`. -/
public theorem distinct_components_center_separation
    {U H : ↑components} (hne : U ≠ H) :
    1 / (4 * jac H) + 1 / (4 * jac U) ≤ dist (central U).val (central H).val ∧
    1 / 4 ≤ dist (central U).val (central H).val * jac H := by
  have hdisj : Disjoint U.val H.val :=
    components_disjoint U.property H.property (fun e => hne (Subtype.ext e))
  have hballU : ball (central U).val (1 / (4 * jac U)) ⊆ U.val := (center_estimate U).1
  have hballH : ball (central H).val (1 / (4 * jac H)) ⊆ H.val := (center_estimate H).1
  have hrU : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith [jac_pos U])
  have hrH : 0 < 1 / (4 * jac H) := div_pos one_pos (by linarith [jac_pos H])
  have hsep : 1 / (4 * jac H) + 1 / (4 * jac U) ≤ dist (central U).val (central H).val := by
    by_contra hlt
    push Not at hlt
    set a := (central H).val
    set b := (central U).val
    set rH := 1 / (4 * jac H)
    set rU := 1 / (4 * jac U)
    by_cases hab : a = b
    · have haH : a ∈ H.val := hballH (mem_ball_self hrH)
      have haU : a ∈ U.val := hab ▸ hballU (mem_ball_self hrU)
      exact Set.disjoint_left.mp hdisj haU haH
    · have hd_pos : 0 < dist b a := dist_pos.mpr (Ne.symm hab)
      let t : ℝ := rH / (rH + rU)
      have ht0 : 0 < t := div_pos hrH (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let x : ℂ := a + (t : ℂ) * (b - a)
      have hxH : x ∈ ball a rH := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x - a = (t : ℂ) * (b - a) := by dsimp only [x]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
        have h1 : t * dist b a < t * (rH + rU) := mul_lt_mul_of_pos_left hlt ht0
        have h2 : t * (rH + rU) = rH := by dsimp only [t]; field_simp [(show rH + rU ≠ 0 by linarith)]
        linarith
      have hxU : x ∈ ball b rU := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x - b = ((1 - t : ℝ) : ℂ) * (a - b) := by
          dsimp only [x]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          ← dist_eq_norm, dist_comm a b]
        have h1 : (1 - t) * dist b a < (1 - t) * (rH + rU) :=
          mul_lt_mul_of_pos_left hlt (by linarith)
        have h2 : (1 - t) * (rH + rU) = rU := by
          dsimp only [t]; field_simp [(show rH + rU ≠ 0 by linarith)]; ring
        linarith
      exact Set.disjoint_left.mp hdisj (hballU hxU) (hballH hxH)
  refine ⟨hsep, ?_⟩
  have h1 : 1 / (4 * jac H) ≤ dist (central U).val (central H).val := by linarith
  have hjacH : 0 < jac H := jac_pos H
  have hmul := mul_le_mul_of_nonneg_right h1 hjacH.le
  have hsimp : 1 / (4 * jac H) * jac H = 1 / 4 := by field_simp [hjacH.ne']
  linarith

/-- Original Theorem 2 (Exact two-sided microscopic period-doubling satellite lock on `FixedScaleDoublingTwin`):
On every `FixedScaleDoublingTwin c` with `InfiniteReturns c`, there exist sequences
`H, D : ℕ → ↑components` and `r : ℕ → ℝ` such that:
- eventually `Punctures.Shape.Window (H k) (r k)` and `r k * jac (H k) → ∞`,
- eventually `period (D k) = 2 * period (H k)`,
- eventually `1 / 4 ≤ dist (central (D k)).val (central (H k)).val * jac (H k) < Double.cost + 1`,
- eventually `jac (H k) < 4 * (Double.cost + 1) * jac (D k)`,
- eventually `(central (D k)).val ∈ ball (central (H k)).val (8 * r k)`,
- `dist (central (D k)).val (central (H k)).val / dist c (central (H k)).val → 0`,
- `dist c (central (D k)).val → Metric.infDist c Mᶜ`. -/
public theorem fixedScaleDoublingTwin_exact_two_sided_microscopic_satellite_lock
    {c : ℂ} (hinf : InfiniteReturns c) (hfs : FixedScaleDoublingTwin c) :
    ∃ (H D : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (H k) (r k)) ∧
      Tendsto (fun k => r k * jac (H k)) atTop atTop ∧
      (∀ᶠ k in atTop, period (D k) = 2 * period (H k)) ∧
      (∀ᶠ k in atTop,
        1 / 4 ≤ dist (central (D k)).val (central (H k)).val * jac (H k) ∧
        dist (central (D k)).val (central (H k)).val * jac (H k) < Double.cost + 1) ∧
      (∀ᶠ k in atTop, jac (H k) < 4 * (Double.cost + 1) * jac (D k)) ∧
      (∀ᶠ k in atTop, (central (D k)).val ∈ ball (central (H k)).val (8 * r k)) ∧
      Tendsto (fun k => dist (central (D k)).val (central (H k)).val /
        dist c (central (H k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (D k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
  obtain ⟨_, _, ε₀, N₀, _, _, hε₀, n, z, H, _, hspec⟩ := hfs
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
    QuadTransferClearDiskWindowRigidityBridge.clearDisk_fixed_scale_diverging_shape_window
      hinf hε₀ N₀ hz hzero hstop hsc hcl
  choose D hD_per hD_dist using fun k => Double.witness (H k)
  have hlarge : ∀ᶠ k in atTop, Double.cost + 1 < 8 * (r k * jac (H k)) := by
    have h8 : Tendsto (fun k => 8 * (r k * jac (H k))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) hrjac
    exact h8.eventually (eventually_gt_atTop (Double.cost + 1))
  have hD_in_win : ∀ᶠ k in atTop, (central (D k)).val ∈ ball (central (H k)).val (8 * r k) := by
    filter_upwards [hlarge] with k hk
    rw [Metric.mem_ball]
    have hjac_pos : 0 < jac (H k) := jac_pos (H k)
    have hlt : dist (central (D k)).val (central (H k)).val * jac (H k) <
        (8 * r k) * jac (H k) := by
      have h1 := hD_dist k
      linarith
    exact lt_of_mul_lt_mul_right hlt hjac_pos.le
  have hD_dbl : ∀ᶠ k in atTop, period (D k) = 2 * period (H k) := by
    filter_upwards [hwin, hD_in_win] with k hwk hin
    rcases hD_per k with hlt | heq
    · exfalso
      have hcl0 : clear (central (H k)).val (8 * r k) (period (H k) - 1 - 0) := by
        simpa [Nat.sub_zero] using hwk.free
      have hge := Ramified.smaller_dist_offset hcl0 (by omega : period (D k) + 0 < period (H k))
      exact (Metric.mem_ball.mp hin).not_ge hge
    · exact heq
  have hD_ne : ∀ᶠ k in atTop, D k ≠ H k := by
    filter_upwards [hD_dbl] with k heq hsame
    rw [hsame] at heq
    have hp := period_pos (H k)
    omega
  have htwo_sided : ∀ᶠ k in atTop,
      1 / 4 ≤ dist (central (D k)).val (central (H k)).val * jac (H k) ∧
      dist (central (D k)).val (central (H k)).val * jac (H k) < Double.cost + 1 := by
    filter_upwards [hD_ne] with k hne
    exact ⟨(distinct_components_center_separation hne).2, hD_dist k⟩
  have hjac_cmp : ∀ᶠ k in atTop, jac (H k) < 4 * (Double.cost + 1) * jac (D k) := by
    filter_upwards [hD_ne] with k hne
    have hsep := (distinct_components_center_separation hne).1
    have hjacH : 0 < jac (H k) := jac_pos (H k)
    have hjacD : 0 < jac (D k) := jac_pos (D k)
    have h1 : 1 / (4 * jac (D k)) < (Double.cost + 1) / jac (H k) := by
      have hlo : 1 / (4 * jac (D k)) ≤ dist (central (D k)).val (central (H k)).val := by
        have : 0 < 1 / (4 * jac (H k)) := div_pos one_pos (by linarith)
        linarith
      have hhi : dist (central (D k)).val (central (H k)).val < (Double.cost + 1) / jac (H k) :=
        (lt_div_iff₀ hjacH).mpr (hD_dist k)
      exact lt_of_le_of_lt hlo hhi
    rw [div_lt_div_iff₀ (by positivity) hjacH] at h1
    linarith
  -- Asymptotics: dist(D_k, H_k) / dist(c, H_k) → 0 and dist(c, D_k) → infDist c Mᶜ
  have hdj : Tendsto (fun k => dist c (central (H k)).val * jac (H k)) atTop atTop := by
    rw [tendsto_atTop_atTop] at hsc ⊢
    intro b
    obtain ⟨M, hM⟩ := hsc ((max b 0) ^ 2)
    refine ⟨M, fun k hk => ?_⟩
    have hsq : (max b 0) ^ 2 ≤ (dist c (central (H k)).val * jac (H k)) ^ 2 := by
      simpa [score] using hM k hk
    have hnn : 0 ≤ dist c (central (H k)).val * jac (H k) :=
      mul_nonneg dist_nonneg (jac_pos (H k)).le
    have hle : max b 0 ≤ dist c (central (H k)).val * jac (H k) := by nlinarith [le_max_right b 0]
    exact (le_max_left b 0).trans hle
  have hratio : Tendsto (fun k => dist (central (D k)).val (central (H k)).val /
      dist c (central (H k)).val) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k => (Double.cost + 1) * (dist c (central (H k)).val * jac (H k))⁻¹)
        atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hdj).const_mul (Double.cost + 1)
    refine squeeze_zero (fun _ => div_nonneg dist_nonneg dist_nonneg) (fun k => ?_) hbound
    have hpos_d : 0 < dist c (central (H k)).val := by
      rw [(hspec k).2.2.2.2.1.dist_eq]
      exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
    have hjacH : 0 < jac (H k) := jac_pos (H k)
    have h1 : dist (central (D k)).val (central (H k)).val ≤ (Double.cost + 1) / jac (H k) :=
      ((lt_div_iff₀ hjacH).mpr (hD_dist k)).le
    calc dist (central (D k)).val (central (H k)).val / dist c (central (H k)).val
        ≤ ((Double.cost + 1) / jac (H k)) / dist c (central (H k)).val :=
          div_le_div_of_nonneg_right h1 hpos_d.le
      _ = (Double.cost + 1) * (dist c (central (H k)).val * jac (H k))⁻¹ := by
          field_simp [hpos_d.ne', hjacH.ne']
  have hreach : Tendsto (fun k => reach c (z k) (n k)) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have hd := Ramified.limit (C := fun _ => c) (Z := z) (N := n)
      (Eventually.of_forall fun k =>
        ⟨hinf.exceptional_mem, Nat.zero_lt_of_lt (hspec k).1, (hspec k).2.2.1.1⟩) hz
    simpa [sub_add_cancel, zero_add] using hd.add_const (Metric.infDist c Mᶜ)
  have hdistH : Tendsto (fun k => dist c (central (H k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have heq : (fun k => dist c (central (H k)).val) = (fun k => reach c (z k) (n k)) :=
      funext fun k => (hspec k).2.2.2.2.1.dist_eq
    simpa [heq] using hreach
  have hdistDH : Tendsto (fun k => dist (central (D k)).val (central (H k)).val) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k => (dist (central (D k)).val (central (H k)).val /
        dist c (central (H k)).val) * dist c (central (H k)).val) atTop
        (𝓝 (0 * Metric.infDist c Mᶜ)) := hratio.mul hdistH
    rw [zero_mul] at hmul
    refine hmul.congr fun k => ?_
    have hpos_d : 0 < dist c (central (H k)).val := by
      rw [(hspec k).2.2.2.2.1.dist_eq]
      exact Ramified.positive hinf (Nat.zero_lt_of_lt (hspec k).1) (hspec k).2.2.1.1
    exact div_mul_cancel₀ _ hpos_d.ne'
  have hdistD : Tendsto (fun k => dist c (central (D k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    have h1 := hdistH.sub hdistDH; rw [sub_zero] at h1
    have h2 := hdistH.add hdistDH; rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
    · have htr := dist_triangle c (central (D k)).val (central (H k)).val
      linarith
    · have htr := dist_triangle c (central (H k)).val (central (D k)).val
      rw [dist_comm (central (H k)).val (central (D k)).val] at htr
      linarith
  exact ⟨H, D, r, hwin, hrjac, hD_dbl, htwo_sided, hjac_cmp, hD_in_win, hratio, hdistD⟩

/-- Original Theorem 3 (Analytic-branch microscopic period-doubling satellite via `single_double`):
On every `FixedScaleDoublingTwin c` with `InfiniteReturns c`, restricting Pass 125's
`Marked.Based` model to `R_micro = singleCost / jac (H k)` yields eventually an analytic
branch `f` on `ball (central H_k) (singleCost / jac H_k)` and a satellite component `D'` with:
- `period D' = 2 * period (H k)`,
- `1 / 4 ≤ dist (central D').val (central (H k)).val * jac (H k) < singleCost`,
- `jac (H k) < 4 * singleCost * jac D'`,
- `critical (period (H k)) (central D').val = f (central D').val`. -/
public theorem fixedScaleDoublingTwin_analytic_branch_microscopic_satellite
    {c : ℂ} (hinf : InfiniteReturns c) (hfs : FixedScaleDoublingTwin c) :
    ∃ H : ℕ → ↑components,
      ∀ᶠ k in atTop, ∃ (f : ℂ → ℂ) (D' : ↑components),
        Marked.Based (central (H k)).val (singleCost / jac (H k)) (period (H k) - 1) f ∧
        period D' = 2 * period (H k) ∧
        1 / 4 ≤ dist (central D').val (central (H k)).val * jac (H k) ∧
        dist (central D').val (central (H k)).val * jac (H k) < singleCost ∧
        jac (H k) < 4 * singleCost * jac D' ∧
        critical (period (H k)) (central D').val = f (central D').val := by
  obtain ⟨δ₀, H, _, _, hbased, hprod, _, _, _, _⟩ :=
    fixedScaleDoublingTwin_marked_based_and_twin_distance_lock hinf hfs
  refine ⟨H, ?_⟩
  have hge : ∀ᶠ k in atTop, singleCost ≤ (δ₀ * dist c (central (H k)).val) * jac (H k) :=
    hprod.eventually (eventually_ge_atTop singleCost)
  filter_upwards [hbased, hge] with k ⟨f, hb⟩ hsc_le
  have hjac_pos : 0 < jac (H k) := jac_pos (H k)
  have hRmicro_pos : 0 < singleCost / jac (H k) := div_pos singleCost_pos hjac_pos
  have hRmicro_le : singleCost / jac (H k) ≤ δ₀ * dist c (central (H k)).val :=
    (div_le_iff₀ hjac_pos).mpr hsc_le
  have hsub : ball (central (H k)).val (singleCost / jac (H k)) ⊆
      ball (central (H k)).val (δ₀ * dist c (central (H k)).val) :=
    ball_subset_ball hRmicro_le
  have hb_micro : Marked.Based (central (H k)).val (singleCost / jac (H k))
      (period (H k) - 1) f :=
    ⟨hRmicro_pos, hRmicro_le.trans hb.width,
      ⟨hb.pull.ana.mono hsub, fun t ht => hb.pull.ends t (hsub ht)⟩, hb.base⟩
  have hcond : singleCost ≤ (singleCost / jac (H k)) *
      ‖centerDerivative (central (H k)).val (period (H k) - 1)‖ := by
    change singleCost ≤ (singleCost / jac (H k)) * jac (H k)
    rw [div_mul_cancel₀ _ hjac_pos.ne']
  obtain ⟨D', hD'_per, hD'_mem, hD'_eq⟩ := Ramified.single_double hb_micro hcond
  have hp_cancel : period (H k) - 1 + 1 = period (H k) := Nat.sub_add_cancel (period_pos (H k))
  rw [hp_cancel] at hD'_per hD'_eq
  have hne : D' ≠ H k := by
    intro hsame
    rw [hsame] at hD'_per
    have hp := period_pos (H k)
    omega
  have hsep := distinct_components_center_separation hne
  have hdist_lt : dist (central D').val (central (H k)).val * jac (H k) < singleCost := by
    have h1 : dist (central D').val (central (H k)).val < singleCost / jac (H k) :=
      Metric.mem_ball.mp hD'_mem
    exact (lt_div_iff₀ hjac_pos).mp h1
  have hjac_cmp : jac (H k) < 4 * singleCost * jac D' := by
    have hjacD : 0 < jac D' := jac_pos D'
    have hlo : 1 / (4 * jac D') ≤ dist (central D').val (central (H k)).val := by
      have : 0 < 1 / (4 * jac (H k)) := div_pos one_pos (by linarith)
      linarith [hsep.1]
    have h1 : 1 / (4 * jac D') < singleCost / jac (H k) :=
      lt_of_le_of_lt hlo (Metric.mem_ball.mp hD'_mem)
    rw [div_lt_div_iff₀ (by positivity) hjac_pos] at h1
    linarith
  exact ⟨f, D', hb_micro, hD'_per, hsep.2, hdist_lt, hjac_cmp, hD'_eq⟩

/-- Original Theorem 4 (Logarithmic Schwarz–Harnack derivative & log-ratio bounds on any zero-free disk):
For any entire `f : ℂ → ℂ`, `c : ℂ`, `R₀ > 0`, `T > 0` with `∀ w ∈ ball c R₀, f w ≠ 0 ∧ ‖f w‖ ≤ T`:
1. `R₀ * ‖deriv f c‖ ≤ 2 * ‖f c‖ * Real.log (T / ‖f c‖)`.
2. For every `w ∈ ball c R₀`,
   `|Real.log (‖f w‖ / ‖f c‖)| ≤ 2 * Real.log (T / ‖f c‖) * (dist c w / R₀) / (1 - dist c w / R₀)`. -/
public theorem zero_free_ball_logarithmic_deriv_bound
    {f : ℂ → ℂ} {c : ℂ} {R₀ T : ℝ}
    (hf : Differentiable ℂ f) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hfree : ∀ w ∈ ball c R₀, f w ≠ 0)
    (hbd : ∀ w ∈ ball c R₀, ‖f w‖ ≤ T) :
    R₀ * ‖deriv f c‖ ≤ 2 * ‖f c‖ * Real.log (T / ‖f c‖) ∧
    ∀ w ∈ ball c R₀,
      |Real.log (‖f w‖ / ‖f c‖)| ≤
        2 * Real.log (T / ‖f c‖) * (dist c w / R₀) / (1 - dist c w / R₀) := by
  have hc_mem : c ∈ ball c R₀ := mem_ball_self hR₀
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr (hfree c hc_mem)
  have hfc_le : ‖f c‖ ≤ T := hbd c hc_mem
  -- Part 2 from Pass 124's zero_free_ball_multiplicative_harnack
  have hlog_ratio : ∀ w ∈ ball c R₀,
      |Real.log (‖f w‖ / ‖f c‖)| ≤
        2 * Real.log (T / ‖f c‖) * (dist c w / R₀) / (1 - dist c w / R₀) := by
    intro w hw
    have hhar := zero_free_ball_multiplicative_harnack hf hR₀ hT hfree hbd hw
    have hfw_pos : 0 < ‖f w‖ := norm_pos_iff.mpr (hfree w hw)
    have hdist_lt : dist c w < R₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hw
    set ρ : ℝ := dist c w / R₀
    have hρ_nn : 0 ≤ ρ := div_nonneg dist_nonneg hR₀.le
    have hρ_lt : ρ < 1 := (div_lt_one hR₀).mpr hdist_lt
    have h1m_pos : 0 < 1 - ρ := by linarith
    have h1p_pos : 0 < 1 + ρ := by linarith
    have hlogT_nn : 0 ≤ Real.log (T / ‖f c‖) :=
      Real.log_nonneg ((one_le_div hfc_pos).mpr hfc_le)
    have hlog_inv : Real.log (‖f c‖ / T) = -Real.log (T / ‖f c‖) := by
      rw [← Real.log_inv, inv_div]
    have hhi_log : Real.log (‖f w‖ / ‖f c‖) ≤ 2 * Real.log (T / ‖f c‖) * ρ / (1 - ρ) := by
      have h1 : Real.log (‖f w‖ / T) ≤
          ((R₀ - dist c w) / (R₀ + dist c w)) * Real.log (‖f c‖ / T) := by
        have hdiv : ‖f w‖ / T ≤ (‖f c‖ / T) ^ ((R₀ - dist c w) / (R₀ + dist c w)) := by
          rw [div_le_iff₀ hT]; linarith [hhar.2]
        have hlg := Real.log_le_log (div_pos hfw_pos hT) hdiv
        rwa [Real.log_rpow (div_pos hfc_pos hT)] at hlg
      have hratio_eq : (R₀ - dist c w) / (R₀ + dist c w) = (1 - ρ) / (1 + ρ) := by
        dsimp only [ρ]; field_simp [hR₀.ne', (show R₀ + dist c w ≠ 0 by linarith [dist_nonneg (x := c) (y := w)])]
      rw [hratio_eq, hlog_inv] at h1
      have hsplit : Real.log (‖f w‖ / ‖f c‖) = Real.log (‖f w‖ / T) + Real.log (T / ‖f c‖) := by
        rw [← Real.log_mul (div_pos hfw_pos hT).ne' (div_pos hT hfc_pos).ne']
        congr 1; field_simp [hT.ne', hfc_pos.ne']
      rw [hsplit]
      have hstep : -((1 - ρ) / (1 + ρ)) * Real.log (T / ‖f c‖) + Real.log (T / ‖f c‖) =
          (2 * ρ / (1 + ρ)) * Real.log (T / ‖f c‖) := by
        field_simp [h1p_pos.ne']; ring
      have hcmp : 2 * ρ / (1 + ρ) ≤ 2 * ρ / (1 - ρ) :=
        div_le_div_of_nonneg_left (by linarith) h1m_pos (by linarith)
      calc Real.log (‖f w‖ / T) + Real.log (T / ‖f c‖)
          ≤ ((1 - ρ) / (1 + ρ)) * -Real.log (T / ‖f c‖) + Real.log (T / ‖f c‖) := by linarith
        _ = (2 * ρ / (1 + ρ)) * Real.log (T / ‖f c‖) := by linarith
        _ ≤ (2 * ρ / (1 - ρ)) * Real.log (T / ‖f c‖) := mul_le_mul_of_nonneg_right hcmp hlogT_nn
        _ = 2 * Real.log (T / ‖f c‖) * ρ / (1 - ρ) := by ring
    have hlo_log : -(2 * Real.log (T / ‖f c‖) * ρ / (1 - ρ)) ≤ Real.log (‖f w‖ / ‖f c‖) := by
      have h1 : ((R₀ + dist c w) / (R₀ - dist c w)) * Real.log (‖f c‖ / T) ≤
          Real.log (‖f w‖ / T) := by
        have hdiv : (‖f c‖ / T) ^ ((R₀ + dist c w) / (R₀ - dist c w)) ≤ ‖f w‖ / T := by
          rw [le_div_iff₀ hT]; linarith [hhar.1]
        have hlg := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hfc_pos hT) _) hdiv
        rwa [Real.log_rpow (div_pos hfc_pos hT)] at hlg
      have hratio_eq : (R₀ + dist c w) / (R₀ - dist c w) = (1 + ρ) / (1 - ρ) := by
        dsimp only [ρ]; field_simp [hR₀.ne', (show R₀ - dist c w ≠ 0 by linarith)]
      rw [hratio_eq, hlog_inv] at h1
      have hsplit : Real.log (‖f w‖ / ‖f c‖) = Real.log (‖f w‖ / T) + Real.log (T / ‖f c‖) := by
        rw [← Real.log_mul (div_pos hfw_pos hT).ne' (div_pos hT hfc_pos).ne']
        congr 1; field_simp [hT.ne', hfc_pos.ne']
      rw [hsplit]
      have hstep : ((1 + ρ) / (1 - ρ)) * -Real.log (T / ‖f c‖) + Real.log (T / ‖f c‖) =
          -(2 * Real.log (T / ‖f c‖) * ρ / (1 - ρ)) := by
        field_simp [h1m_pos.ne']; ring
      linarith
    exact abs_le.mpr ⟨hlo_log, hhi_log⟩
  -- Part 1: derivative bound R₀ * ‖deriv f c‖ ≤ 2 * ‖f c‖ * Real.log (T / ‖f c‖)
  refine ⟨?_, hlog_ratio⟩
  rcases eq_or_lt_of_le hfc_le with hfc_eq | hfc_lt
  · -- Boundary case ‖f c‖ = T: f is constant on ball c R₀, so deriv f c = 0
    have hmax : IsMaxOn (norm ∘ f) (ball c R₀) c := by
      intro z hz; change ‖f z‖ ≤ ‖f c‖; rw [hfc_eq]; exact hbd z hz
    have hconst : Set.EqOn f (Function.const ℂ (f c)) (ball c R₀) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball c R₀).isPreconnected isOpen_ball hf.differentiableOn hc_mem hmax
    have hfev : f =ᶠ[𝓝 c] fun _ => f c :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball c R₀, isOpen_ball.mem_nhds hc_mem, hconst⟩
    have hd0 : deriv f c = 0 := by rw [hfev.deriv_eq]; simp
    rw [hd0, norm_zero, mul_zero, hfc_eq, div_self hT.ne', Real.log_one, mul_zero]
  · -- Strict case ‖f c‖ < T: Schwarz derivative bound on Cayley transform φ
    obtain ⟨L, hL_diff, hL_exp⟩ := zero_free_ball_exists_holomorphic_log hf hR₀ hfree
    let h : ℂ → ℂ := fun z => L z - (Real.log T : ℂ)
    have hh_diff : DifferentiableOn ℂ h (ball c R₀) := hL_diff.sub (differentiableOn_const _)
    have hh_norm : ∀ z ∈ ball c R₀, Real.exp (h z).re = ‖f z‖ / T := by
      intro z hz
      have hre : (h z).re = (L z).re - Real.log T := by simp [h]
      rw [hre, Real.exp_sub, Real.exp_log hT, ← Complex.norm_exp, hL_exp z hz]
    have hh_re_le : ∀ z ∈ ball c R₀, (h z).re ≤ 0 := fun z hz =>
      Real.exp_le_one_iff.mp (by rw [hh_norm z hz]; exact (div_le_one hT).mpr (hbd z hz))
    have hhc_re_lt : (h c).re < 0 :=
      Real.exp_lt_one_iff.mp (by rw [hh_norm c hc_mem]; exact (div_lt_one hT).mpr hfc_lt)
    let φ : ℂ → ℂ := fun z => (h z - h c) / (h z + star (h c))
    have hden_ne : ∀ z ∈ ball c R₀, h z + star (h c) ≠ 0 := by
      intro z hz h0
      have hre0 : (h z + star (h c)).re = 0 := by rw [h0]; simp
      have hre_neg : (h z + star (h c)).re < 0 := by
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
        linarith [hh_re_le z hz, hhc_re_lt]
      linarith
    have hφ_diff : DifferentiableOn ℂ φ (ball c R₀) :=
      (hh_diff.sub (differentiableOn_const _)).div (hh_diff.add (differentiableOn_const _)) hden_ne
    have hφ_c : φ c = 0 := by dsimp only [φ]; rw [sub_self, zero_div]
    have hφ_maps : Set.MapsTo φ (ball c R₀) (closedBall (φ c) 1) := by
      intro z hz
      rw [hφ_c, Metric.mem_closedBall, dist_zero_right]
      dsimp only [φ]
      rw [norm_div]
      refine (div_le_one (norm_pos_iff.mpr (hden_ne z hz))).mpr ?_
      have hsq : Complex.normSq (h z - h c) ≤ Complex.normSq (h z + star (h c)) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        have h1 := hh_re_le z hz
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg (h z - h c)), ← Real.sqrt_sq (norm_nonneg (h z + star (h c))),
        Complex.sq_norm, Complex.sq_norm]
      exact Real.sqrt_le_sqrt hsq
    have hderiv_φ_le : ‖deriv φ c‖ ≤ 1 / R₀ :=
      Complex.norm_deriv_le_div_of_mapsTo_ball hφ_diff hφ_maps hR₀
    -- Compute deriv φ c = deriv h c / (h c + star (h c)) and deriv f c = f c * deriv h c
    have hh_at : DifferentiableAt ℂ h c := hh_diff.differentiableAt (isOpen_ball.mem_nhds hc_mem)
    have hL_at : DifferentiableAt ℂ L c := hL_diff.differentiableAt (isOpen_ball.mem_nhds hc_mem)
    have hderiv_h_eq : deriv h c = deriv L c := by
      dsimp only [h]; exact deriv_sub_const _
    have hderiv_f_eq : deriv f c = f c * deriv L c := by
      have hev : (fun z => Complex.exp (L z)) =ᶠ[𝓝 c] f :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball c R₀, isOpen_ball.mem_nhds hc_mem, hL_exp⟩
      have hd := (hL_at.hasDerivAt.cexp).deriv
      rw [hev.deriv_eq, hL_exp c hc_mem] at hd
      exact hd
    have hderiv_φ_eq : deriv φ c = deriv h c / (h c + star (h c)) := by
      have h1 : HasDerivAt (fun z => h z - h c) (deriv h c) c := hh_at.hasDerivAt.sub_const (h c)
      have h2 : HasDerivAt (fun z => h z + star (h c)) (deriv h c) c :=
        hh_at.hasDerivAt.add_const (star (h c))
      have hd := (h1.div h2 (hden_ne c hc_mem)).deriv
      have hsimp : (deriv h c * (h c + star (h c)) - (h c - h c) * deriv h c) /
          (h c + star (h c)) ^ 2 = deriv h c / (h c + star (h c)) := by
        rw [sub_self, zero_mul, sub_zero, sq, mul_div_mul_right _ _ (hden_ne c hc_mem)]
      exact hd.trans hsimp
    have hden_norm : ‖h c + star (h c)‖ = 2 * Real.log (T / ‖f c‖) := by
      have hsum : h c + star (h c) = ((2 * (h c).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp; ring
      rw [hsum, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      have hlog_eq : -(h c).re = Real.log (T / ‖f c‖) := by
        have := hh_norm c hc_mem
        have h1 : (h c).re = Real.log (‖f c‖ / T) := by rw [← this, Real.log_exp]
        rw [h1, ← Real.log_inv, inv_div]
      linarith
    have hnorm_φ : ‖deriv φ c‖ = ‖deriv f c‖ / (‖f c‖ * (2 * Real.log (T / ‖f c‖))) := by
      rw [hderiv_φ_eq, norm_div, hden_norm, hderiv_h_eq]
      have hnorm_f : ‖deriv f c‖ = ‖f c‖ * ‖deriv L c‖ := by rw [hderiv_f_eq, norm_mul]
      rw [hnorm_f, mul_div_mul_left _ _ hfc_pos.ne']
    rw [hnorm_φ] at hderiv_φ_le
    have hlog_pos : 0 < Real.log (T / ‖f c‖) :=
      Real.log_pos ((one_lt_div hfc_pos).mpr hfc_lt)
    rw [div_le_div_iff₀ (by positivity) hR₀] at hderiv_φ_le
    linarith

/-- Original Theorem 5 (Logarithmic derivative & log-disk Harnack sharpening on `Periods.hidden`):
For every `c ∈ Periods.hidden` (`R₀ := Metric.infDist c Mᶜ > 0`) and every `n : ℕ`:
1. `R₀ * ‖deriv (critical n) c‖ ≤ 2 * ‖critical n c‖ * Real.log (2 / ‖critical n c‖)`.
2. `R₀ * ‖deriv (critical (n + 1)) c - 1‖ ≤ 4 * ‖critical n c‖ ^ 2 * Real.log (2 / ‖critical n c‖)`.
3. Whenever `‖critical n c‖ < 2` and
   `dist c w ≤ R₀ / (1 + 2 * Real.log (2 / ‖critical n c‖) / Real.log 2)`,
   `(1 / 2) * ‖critical n c‖ ≤ ‖critical n w‖ ∧ ‖critical n w‖ ≤ 2 * ‖critical n c‖`. -/
public theorem hidden_logarithmic_deriv_and_log_disk_harnack_sharpening
    {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ) :
    let R₀ := Metric.infDist c Mᶜ
    R₀ * ‖deriv (critical n) c‖ ≤ 2 * ‖critical n c‖ * Real.log (2 / ‖critical n c‖) ∧
    R₀ * ‖deriv (critical (n + 1)) c - 1‖ ≤
      4 * ‖critical n c‖ ^ 2 * Real.log (2 / ‖critical n c‖) ∧
    (‖critical n c‖ < 2 → ∀ w : ℂ,
      dist c w ≤ R₀ / (1 + 2 * Real.log (2 / ‖critical n c‖) / Real.log 2) →
      (1 / 2) * ‖critical n c‖ ≤ ‖critical n w‖ ∧ ‖critical n w‖ ≤ 2 * ‖critical n c‖) := by
  dsimp only
  set R₀ := Metric.infDist c Mᶜ
  obtain ⟨hR₀, _, hfree_bd, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
  obtain ⟨hderiv, hlog_ratio⟩ := zero_free_ball_logarithmic_deriv_bound (critical_entire n)
    hR₀ (by norm_num : (0 : ℝ) < 2) (fun z hz => (hfree_bd z hz n).1)
    (fun z hz => (hfree_bd z hz n).2)
  have hsucc : R₀ * ‖deriv (critical (n + 1)) c - 1‖ ≤
      4 * ‖critical n c‖ ^ 2 * Real.log (2 / ‖critical n c‖) := by
    have hsub : deriv (critical (n + 1)) c - 1 = 2 * critical n c * deriv (critical n) c := by
      rw [param_succ c n]; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat]
    calc R₀ * (2 * ‖critical n c‖ * ‖deriv (critical n) c‖)
        = 2 * ‖critical n c‖ * (R₀ * ‖deriv (critical n) c‖) := by ring
      _ ≤ 2 * ‖critical n c‖ * (2 * ‖critical n c‖ * Real.log (2 / ‖critical n c‖)) :=
          mul_le_mul_of_nonneg_left hderiv (by positivity)
      _ = 4 * ‖critical n c‖ ^ 2 * Real.log (2 / ‖critical n c‖) := by ring
  refine ⟨hderiv, hsucc, ?_⟩
  intro hlt w hw_dist
  have hfc_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr (hfree_bd c (mem_ball_self hR₀) n).1
  have hL_pos : 0 < Real.log (2 / ‖critical n c‖) :=
    Real.log_pos ((one_lt_div hfc_pos).mpr hlt)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 2 * Real.log (2 / ‖critical n c‖) / Real.log 2
  have hK_pos : 0 < K := div_pos (by positivity) hlog2_pos
  have hw_ball : w ∈ ball c R₀ := by
    rw [Metric.mem_ball, dist_comm]
    have h1 : R₀ / (1 + K) < R₀ := div_lt_self hR₀ (by linarith)
    exact lt_of_le_of_lt hw_dist h1
  have hfw_pos : 0 < ‖critical n w‖ := norm_pos_iff.mpr (hfree_bd w hw_ball n).1
  set ρ : ℝ := dist c w / R₀
  have hρ_le : ρ ≤ 1 / (1 + K) := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ hR₀ (by linarith), one_mul]
    exact (le_div_iff₀ (by linarith)).mp hw_dist
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_le (by rw [div_lt_one (by linarith)]; linarith)
  have hfrac_le : ρ / (1 - ρ) ≤ 1 / K := by
    rw [div_le_div_iff₀ (by linarith) hK_pos, one_mul]
    have h1 : ρ * (1 + K) ≤ 1 := (le_div_iff₀ (by linarith)).mp (by simpa [one_div] using hρ_le)
    linarith
  have hlog_bd : |Real.log (‖critical n w‖ / ‖critical n c‖)| ≤ Real.log 2 := by
    have h1 := hlog_ratio w hw_ball
    have h2 : 2 * Real.log (2 / ‖critical n c‖) * (dist c w / R₀) / (1 - dist c w / R₀) =
        (2 * Real.log (2 / ‖critical n c‖)) * (ρ / (1 - ρ)) := by dsimp only [ρ]; ring
    rw [h2] at h1
    have h3 : (2 * Real.log (2 / ‖critical n c‖)) * (1 / K) = Real.log 2 := by
      dsimp only [K]; field_simp [hL_pos.ne', hlog2_pos.ne']
    calc |Real.log (‖critical n w‖ / ‖critical n c‖)|
        ≤ (2 * Real.log (2 / ‖critical n c‖)) * (ρ / (1 - ρ)) := h1
      _ ≤ (2 * Real.log (2 / ‖critical n c‖)) * (1 / K) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = Real.log 2 := h3
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlog_bd
  refine ⟨?_, ?_⟩
  · have h1 : Real.log (1 / 2) ≤ Real.log (‖critical n w‖ / ‖critical n c‖) := by
      rw [one_div, Real.log_inv]; exact hlo
    have h2 : (1 / 2 : ℝ) ≤ ‖critical n w‖ / ‖critical n c‖ :=
      (Real.log_le_log_iff (by norm_num) (div_pos hfw_pos hfc_pos)).mp h1
    exact (le_div_iff₀ hfc_pos).mp h2
  · have h2 : ‖critical n w‖ / ‖critical n c‖ ≤ 2 :=
      (Real.log_le_log_iff (div_pos hfw_pos hfc_pos) (by norm_num)).mp hhi
    exact (div_le_iff₀ hfc_pos).mp h2

end

end MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
