module

public import MandelbrotArea.QuadTransferKoebeHiddenDescentHorizonCircuitBridge
public import MandelbrotArea.SurgeryTwoScaleCoverage
public import MandelbrotArea.SurgeryRayProductCoverage
public import MandelbrotArea.SurgeryPressureCoverage
public import MandelbrotArea.SurgeryWholeProductCritical
public import MandelbrotArea.RimReturnCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 153: No-`Low` `Surgery.TwoScale` Quadratic `Strip.weight` Blowup, Automatic
# `Surgery.RayProduct`/`Surgery.Pressure` Lock, Cell 1 `StrictInterior` Fixed-Gain
# `WholeProduct` + `WideFlat` Confrontation, `Periods.hidden` Injective Divergent-Period
# Descent Chain, and Universal `RimReturn.FullPull` Dichotomy

1. **No-`Low` Automatic `Surgery.TwoScale` Quadratic `Strip.weight` Blowup (All 5 Cells):**
   Instantiating `Surgery.TwoScale.obstruction` at `R = (1 + δ) * dist c (central H).val` and
   `T = (1 + δ) / δ` for every `δ ∈ (0, 1]` yields, with NO `Visits.Low` and NO `10^34 ≤ times n H`,
   `B * (times n H)^2 < ((1 + δ) / δ)^3 * (1 + Real.log (((n : ℝ) + 1)^3) + Strip.weight c n ((1 + δ) * d))`,
   and whenever `1 + Real.log (((n : ℝ) + 1)^3) ≤ (times n H)^2`, pure quadratic blowup
   `B * (times n H)^2 < Strip.weight c n ((1 + δ) * dist c (central H).val)`.

2. **No-`Low` `Surgery.RayProduct` & Automatic `Surgery.Pressure` Blowup at `10^34 ≤ times n H`
   (All 5 Cells):**
   Proves automatically (via `Surgery.Parabola.obstruction` and `Surgery.Edge.scales`) that
   `Surgery.RayProduct.offset H ≤ min (Surgery.Parabola.reach n H) (dist c (central H).val / 2)`
   eventually for every `Cluster.Nearest c n H` with `10^34 ≤ times n H`, firing BOTH
   `Surgery.RayProduct.many` / `growing` (local period window `≤ 4 * period H`) and
   `Surgery.Pressure.obstruction` / `disk_coverage` at `R = 2 * d, T = 2`, all with NO `Visits.Low`.

3. **Cell 1 `StrictInteriorMacroscopicWindowPeer` Confrontation with `Surgery.WholeProduct`
   and `Surgery.WideFlat`:**
   At every strict-interior scale `n = period (U k) - 1` (where `ε ≤ Contacts.gain c n` holds),
   any uniform derivative ceiling `‖dyn c (period (U k))‖ ≤ B` triggers BOTH:
   - `Surgery.WholeProduct.critical_obstruction` (and its `l = j` derivative-jump corollary
     `∃ i < n, A * ‖dyn c i‖ < ‖dyn c n‖`), AND
   - `Surgery.WideFlat.alternative` + `Surgery.WideFlat.initial` (so any dynamical-plane
     `Surgery.WideFlat.Shield c (n / q) ‖critical n c‖ B'` forces `LocalCubic.Target.Initial c n q α`).

4. **`Periods.hidden` Injective Divergent-Period Descent Chain (Cells 4–5) & Universal
   `RimReturn.FullPull` Dichotomy (All 5 Cells):**
   Upgrades Pass 152's `hidden_iterated_parabola_descent_chain` with `Function.Injective H`,
   `Tendsto (fun k => period (H k)) atTop atTop`, and a convergent distance limit `L ≥ R₀`,
   and packages `RimReturn.FullPull.PersistentPairs c ∨ RimReturn.FullPull.Missing c`
   across all 5 open cells.

5. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_hidden_descent_horizon_circuit_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_twoscale_pressure_wholeproduct_cells`.
-/

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Univalent
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull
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
open MandelbrotArea.QuadTransferKoebeCrowdClusterPrefixBridge
open MandelbrotArea.QuadTransferKoebeShieldedWindowDensityBridge
open MandelbrotArea.QuadTransferKoebeApproachMarginGainBridge
open MandelbrotArea.QuadTransferKoebeFiniteSheetGainLowBridge
open MandelbrotArea.QuadTransferKoebeBlocksCascadeDoublingBridge
open MandelbrotArea.QuadTransferKoebeParabolaLayerHiddenBridge
open MandelbrotArea.QuadTransferKoebeHiddenDescentHorizonCircuitBridge

namespace MandelbrotArea.QuadTransferKoebeTwoScalePressureWholeProductBridge
noncomputable section

/-- Original Theorem 1 (No-`Low` Automatic `Surgery.TwoScale` Quadratic `Strip.weight` Blowup —
All 5 Open Cells):
For every `c ∉ attracting` with `¬Ample c`, every `δ ∈ (0, 1]`, and every `B ≥ 1`, eventually
for ALL `n` (NO `Visits.Low`, NO `10^34 ≤ times n H`) and every `Cluster.Nearest c n H`:
1. `B * (times n H)^2 < ((1 + δ) / δ)^3 * (1 + Real.log (((n : ℝ) + 1)^3) + Strip.weight c n ((1 + δ) * d))`;
2. Whenever `1 + Real.log (((n : ℝ) + 1)^3) ≤ (times n H)^2`, pure quadratic blowup
   `B * (times n H)^2 < Strip.weight c n ((1 + δ) * dist c (central H).val)`. -/
public theorem not_ample_twoScale_noLow_strip_weight_blowup
    {c : ℂ} (hc : c ∉ attracting) (hnotA : ¬Ample c)
    {δ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B) :
    (∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      B * (Surgery.Crowd.times n H) ^ 2 <
        ((1 + δ) / δ) ^ 3 *
          (1 + Real.log (((n : ℝ) + 1) ^ 3) +
            Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val))) ∧
    (∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      1 + Real.log (((n : ℝ) + 1) ^ 3) ≤ (Surgery.Crowd.times n H) ^ 2 →
        B * (Surgery.Crowd.times n H) ^ 2 <
          Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val)) := by
  have hT_ge1 : (1 : ℝ) ≤ (1 + δ) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hT_pos : (0 : ℝ) < (1 + δ) / δ := lt_of_lt_of_le zero_lt_one hT_ge1
  have hpart1 : ∀ {B' : ℝ}, 1 ≤ B' →
      ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
        B' * (Surgery.Crowd.times n H) ^ 2 <
          ((1 + δ) / δ) ^ 3 *
            (1 + Real.log (((n : ℝ) + 1) ^ 3) +
              Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val)) := by
    intro B' hB'
    filter_upwards [Surgery.TwoScale.obstruction hc hB' hnotA] with n hn H hH
    have hd_pos : 0 < dist c (central H).val := center_dist_pos hc H
    have hR_pos : 0 < (1 + δ) * dist c (central H).val := by positivity
    have hR_le2d : (1 + δ) * dist c (central H).val ≤ 2 * dist c (central H).val := by
      nlinarith
    have hmargin : (1 + δ) * dist c (central H).val ≤
        (1 + δ) / δ * ((1 + δ) * dist c (central H).val - dist c (central H).val) := by
      have hsub : (1 + δ) * dist c (central H).val - dist c (central H).val =
          δ * dist c (central H).val := by ring
      rw [hsub]
      have heq : (1 + δ) / δ * (δ * dist c (central H).val) =
          (1 + δ) * dist c (central H).val := by
        field_simp [hδ0.ne']
      exact le_of_eq heq.symm
    have hobs := hn H ((1 + δ) * dist c (central H).val) ((1 + δ) / δ)
      hH hR_pos hT_ge1 hR_le2d hmargin
    simpa [Surgery.Prefix.burden, mul_one] using hobs
  refine ⟨hpart1 hB, ?_⟩
  have hT3_ge1 : (1 : ℝ) ≤ ((1 + δ) / δ) ^ 3 := one_le_pow₀ hT_ge1
  have hT3_pos : (0 : ℝ) < ((1 + δ) / δ) ^ 3 := pow_pos hT_pos 3
  have hB'_ge1 : (1 : ℝ) ≤ ((1 + δ) / δ) ^ 3 * (B + 1) := by
    nlinarith
  filter_upwards [hpart1 hB'_ge1] with n hn H hH hlog
  have h1 := hn H hH
  have h2 : ((1 + δ) / δ) ^ 3 * ((B + 1) * (Surgery.Crowd.times n H) ^ 2) <
      ((1 + δ) / δ) ^ 3 *
        (1 + Real.log (((n : ℝ) + 1) ^ 3) +
          Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val)) := by
    simpa [mul_assoc] using h1
  have h3 := lt_of_mul_lt_mul_left h2 hT3_pos.le
  linarith

/-- Original Theorem 2 (No-`Low` `Surgery.RayProduct` & Automatic `Surgery.Pressure` Blowup
at `10^34 ≤ times n H` — All 5 Open Cells):
For every `c ∉ attracting` with `¬Ample c` and every `B ≥ 1`, eventually for ALL `n`
(NO `Visits.Low`) and every `Cluster.Nearest c n H` with `10^34 ≤ times n H`:
- `RayProduct.many` and `RayProduct.growing` fire on the local period window `≤ 4 * period H`;
- `RayProduct.offset H ≤ min (Parabola.reach n H) (dist c (central H).val / 2)` holds automatically;
- `Pressure.obstruction` and `Pressure.disk_coverage` fire at `R = 2 * dist c (central H).val`,
  `T = 2`, and `t = min (Parabola.reach n H) (dist c (central H).val / 2)`. -/
public theorem not_ample_noLow_rayProduct_and_automatic_pressure_blowup
    {c : ℂ} (hc : c ∉ attracting) (hnotA : ¬Ample c) {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      (10 : ℝ) ^ 34 ≤ Surgery.Crowd.times n H →
      let d := dist c (central H).val
      let t := min (Surgery.Parabola.reach n H) (d / 2)
      B * (Surgery.Crowd.times n H) ^ 2 <
        ∑ G ∈ Surgery.RayProduct.neighborhood c H (Surgery.RayProduct.width n H),
          Surgery.Crowd.times n G ∧
      B * Surgery.Crowd.times n H <
        Surgery.RayProduct.weight c H (Surgery.RayProduct.width n H) ∧
      Surgery.RayProduct.offset H ≤ t ∧
      B * Surgery.Parabola.reach n H *
          (Surgery.Pressure.strength c n H (2 * d) t + Surgery.Crowd.times n H) <
        8 * Surgery.Prefix.burden c n 1 (2 * d) * t ∧
      B * Surgery.Parabola.reach n H *
          Surgery.Strip.weight (central H).val (Surgery.Prefix.complete n H) t <
        8 * Surgery.Prefix.burden c n 1 (2 * d) * t := by
  have hdisk : ∀ᶠ n : ℕ in atTop, ∀ (H : ↑components) (R T t : ℝ),
      Surgery.TwoScale.Path c n H R T →
      Surgery.RayProduct.offset H ≤ t →
      t ≤ Surgery.Parabola.reach n H →
      2 * t ≤ dist c (central H).val →
      t + dist c (central H).val ≤ R →
      B * Surgery.Parabola.reach n H *
          Surgery.Strip.weight (central H).val (Surgery.Prefix.complete n H) t <
        T ^ 3 * Surgery.Prefix.burden c n 1 R * t := by
    by_contra! h
    exact hnotA (Surgery.Pressure.disk_coverage hc hB h)
  filter_upwards [Surgery.RayProduct.many hc hB hnotA,
    Surgery.RayProduct.growing hc hB hnotA,
    Surgery.Parabola.obstruction hc (by norm_num : (0 : ℝ) < 2 * 10 ^ 12) hnotA,
    Surgery.Pressure.obstruction hc hB hnotA,
    hdisk] with n hmany hgrow hpara hpres hdk H hH htimes
  dsimp only
  set d := dist c (central H).val
  set t := min (Surgery.Parabola.reach n H) (d / 2)
  have hd_pos : 0 < d := center_dist_pos hc H
  have htimes1 : 1 ≤ Surgery.Crowd.times n H := Surgery.Crowd.times_one hH.1
  have hrad_pos : 0 < Surgery.Edge.radius H := Surgery.Edge.pos H
  have hoff_le_reach : Surgery.RayProduct.offset H ≤ Surgery.Parabola.reach n H := by
    rw [Surgery.RayProduct.offset, Surgery.Parabola.reach]
    have hmul : (10 : ℝ) ^ 34 * Surgery.Edge.radius H ≤
        Surgery.Crowd.times n H * Surgery.Edge.radius H :=
      mul_le_mul_of_nonneg_right htimes hrad_pos.le
    linarith
  have hoff_le_halfd : Surgery.RayProduct.offset H ≤ d / 2 := by
    have hpo := hpara H hH
    have hsc := (Surgery.Edge.scales H).2
    have hjac_pos : 0 < jac H := jac_pos H
    have h1 : 2 * Surgery.RayProduct.offset H * jac H ≤ 2 * 10 ^ 12 := by
      rw [Surgery.RayProduct.offset]
      nlinarith
    have h2 : 2 * 10 ^ 12 ≤ 2 * 10 ^ 12 * Surgery.Crowd.times n H := by nlinarith
    have h3 : 2 * Surgery.RayProduct.offset H * jac H < d * jac H := lt_of_le_of_lt (h1.trans h2) hpo
    have h4 : 2 * Surgery.RayProduct.offset H < d := lt_of_mul_lt_mul_right h3 hjac_pos.le
    linarith
  have hoff_le_t : Surgery.RayProduct.offset H ≤ t := le_min hoff_le_reach hoff_le_halfd
  have hpath : Surgery.TwoScale.Path c n H (2 * d) 2 :=
    ⟨hc, hH, htimes, by positivity, by norm_num, le_rfl, by linarith⟩
  have ht_le_reach : t ≤ Surgery.Parabola.reach n H := min_le_left _ _
  have h2t_le_d : 2 * t ≤ d := by
    have h := min_le_right (Surgery.Parabola.reach n H) (d / 2)
    linarith
  have ht_add_d : t + d ≤ 2 * d := by linarith
  have hpres_eq : (2 : ℝ) ^ 3 = 8 := by norm_num
  refine ⟨hmany H hH htimes, hgrow H hH htimes, hoff_le_t, ?_, ?_⟩
  · simpa [hpres_eq] using hpres H (2 * d) 2 t hpath hoff_le_t ht_le_reach h2t_le_d
  · simpa [hpres_eq] using hdk H (2 * d) 2 t hpath hoff_le_t ht_le_reach h2t_le_d ht_add_d

/-- Original Theorem 3 (Cell 1 `StrictInteriorMacroscopicWindowPeer` Confrontation with
`Surgery.WholeProduct.critical_obstruction` and `Surgery.WideFlat`):
On every `c` with `Renorm.InfiniteReturns c`, `¬Ample c`, and
`StrictInteriorMacroscopicWindowPeer c`:
1. Universal `Surgery.WholeProduct.critical_obstruction` + its `l = j` derivative-jump corollary
   `A * ‖dyn c i‖ < ‖dyn c n‖` under any fixed `‖dyn c (n + 1)‖ ≤ B` and `δ ≤ Contacts.gain c n`;
2. Along the witnessing strict-interior sequence `(ε, U, r)` (where `ε ≤ Contacts.gain c (period (U k) - 1)`
   holds along every active index `k`), any uniform ceiling `‖dyn c (period (U k))‖ ≤ B` forces
   BOTH the `WholeProduct.critical_obstruction` product-and-derivative jump AND the
   `WideFlat.alternative` / `WideFlat.initial` (`Shield → LocalCubic.Target.Initial`) lock. -/
public theorem strictInterior_wholeProduct_and_wideFlat_fixed_gain_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    (∀ {δ A B : ℝ}, 0 < δ → 0 < A → 0 < B →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ i j, i + j < n ∧
          (∀ l ≤ n, A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖critical l c‖ ^ 2 * ‖dyn c n‖) ∧
          A * ‖dyn c i‖ < ‖dyn c n‖) ∧
    (StrictInteriorMacroscopicWindowPeer c →
      ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
        0 < ε ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto (fun k => period (U k)) atTop atTop ∧
        (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
        (∀ {A B : ℝ}, 0 < A → 0 < B →
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ‖dyn c (period (U k))‖ ≤ B →
            ∃ i j, i + j < period (U k) - 1 ∧
              (∀ l ≤ period (U k) - 1,
                A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) <
                  ‖critical l c‖ ^ 2 * ‖dyn c (period (U k) - 1)‖) ∧
              A * ‖dyn c i‖ < ‖dyn c (period (U k) - 1)‖) ∧
        (∀ {B B' α : ℝ} {q : ℕ}, 0 < B → 1 ≤ B' → 0 < q → 0 < α →
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ‖dyn c (period (U k))‖ ≤ B →
            Surgery.WideFlat.Shield c ((period (U k) - 1) / q)
              ‖critical (period (U k) - 1) c‖ B' →
            LocalCubic.Target.Initial c (period (U k) - 1) q α)) := by
  have hexc : c ∈ exceptional := hinf.exceptional_mem
  have hna : c ∉ attracting := hexc.2
  have hwp : ∀ {δ A B : ℝ}, 0 < δ → 0 < A → 0 < B →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ i j, i + j < n ∧
          (∀ l ≤ n, A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖critical l c‖ ^ 2 * ‖dyn c n‖) ∧
          A * ‖dyn c i‖ < ‖dyn c n‖ := by
    intro δ A B hδ hA hB
    filter_upwards [Surgery.WholeProduct.critical_obstruction hexc hnotA hδ hA hB] with n hn hdyn hgain
    obtain ⟨i, j, hij, hl⟩ := hn hdyn hgain
    have hcj_pos : 0 < ‖critical j c‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero hna j))
    have hlj := hl j (by omega)
    have hjump : A * ‖dyn c i‖ < ‖dyn c n‖ := by
      have hlj' : ‖critical j c‖ ^ 2 * (A * ‖dyn c i‖) < ‖critical j c‖ ^ 2 * ‖dyn c n‖ := by
        linarith
      exact lt_of_mul_lt_mul_left hlj' hcj_pos.le
    exact ⟨i, j, hij, hl, hjump⟩
  refine ⟨hwp, fun hsi => ?_⟩
  rcases hsi with ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩
  have hgain_ev : ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      2 ≤ period (U k) ∧ ε ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hpk hrk hdist
    refine ⟨hpk, ?_⟩
    have hclear : Schottky.clear c (4 * r k) (period (U k) - 1) := by
      intro t ht i hi
      have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
        rw [Metric.mem_ball] at ht ⊢
        have htri := dist_triangle t c (central (U k)).val
        have hlt1 : 4 / (1 + ε) < 4 := by
          rw [div_lt_iff₀ (by linarith : 0 < 1 + ε)]
          linarith
        have h4lt : dist c (central (U k)).val < 4 * r k :=
          hdist.trans_lt (mul_lt_mul_of_pos_right hlt1 hrk)
        linarith
      exact hwk.free t ht_in i hi
    have hprox_prev : 4 * r k ≤ Contacts.proximity c (period (U k) - 2) := by
      by_contra hlt
      push Not at hlt
      have hspec := (Contacts.closest_spec c (period (U k) - 2)).1
      have hG_per : period (Contacts.closest c (period (U k) - 2)) ≤ period (U k) - 1 := by omega
      have hG_in : (central (Contacts.closest c (period (U k) - 2))).val ∈ ball c (4 * r k) := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt
      have hG_pos : 0 < period (Contacts.closest c (period (U k) - 2)) := period_pos _
      exact hclear (central (Contacts.closest c (period (U k) - 2))).val hG_in
        (period (Contacts.closest c (period (U k) - 2)) - 1) (by omega) (central_hit _).hit
    have hprox_cur : Contacts.proximity c (period (U k) - 1) ≤ dist c (central (U k)).val := by
      have hle := (Contacts.closest_spec c (period (U k) - 1)).2 (U k) (by omega)
      simpa [Contacts.proximity, dist_comm] using hle
    have hprox_pos : 0 < Contacts.proximity c (period (U k) - 1) :=
      Contacts.proximity_pos hna (period (U k) - 1)
    unfold Contacts.gain
    have hsub : period (U k) - 1 - 1 = period (U k) - 2 := by omega
    rw [hsub]
    have hpos1 : 0 < 1 + ε := by linarith
    have hmul : (1 + ε) * dist c (central (U k)).val ≤ 4 * r k := by
      have h1 := mul_le_mul_of_nonneg_left hdist hpos1.le
      have h2 : (1 + ε) * (4 / (1 + ε) * r k) = 4 * r k := by field_simp [hpos1.ne']
      linarith
    have h1 : (1 + ε) * Contacts.proximity c (period (U k) - 1) ≤
        Contacts.proximity c (period (U k) - 2) := by
      nlinarith
    have h2 : 1 + ε ≤ Contacts.proximity c (period (U k) - 2) /
        Contacts.proximity c (period (U k) - 1) :=
      (le_div_iff₀ hprox_pos).mpr h1
    linarith
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hper ⊢
    intro N
    obtain ⟨K, hK⟩ := hper (N + 1)
    exact ⟨K, fun k hk => by have := hK k hk; omega⟩
  refine ⟨ε, U, r, hε, hr0, hper, hfreq, ?_, ?_⟩
  · intro A B hA hB
    filter_upwards [hgain_ev, hper_sub.eventually (hwp hε hA hB)] with k hgk hwpk hrk hdist hdyn
    obtain ⟨hpk, hgain⟩ := hgk hrk hdist
    have hsub1 : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsub1] at hwpk
    exact hwpk hdyn hgain
  · intro B B' α q hB hB' hq hα
    filter_upwards [hgain_ev,
      hper_sub.eventually (Surgery.WideFlat.initial hinf hnotA hε hB hq hB' hα)]
      with k hgk hwfk hrk hdist hdyn hsh
    obtain ⟨hpk, hgain⟩ := hgk hrk hdist
    have hsub1 : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsub1] at hwfk
    exact hwfk hdyn hgain hsh

/-- Original Theorem 4 (`Periods.hidden` Injective Divergent-Period Descent Chain & Universal
`RimReturn.FullPull` Dichotomy):
1. On every `c ∈ Periods.hidden`, Pass 152's iterated `Parabola.Step` descent chain `H : ℕ → ↑components`
   is strictly injective (`Function.Injective H`), has divergent periods
   `Tendsto (fun k => period (H k)) atTop atTop`, and has a convergent distance limit `L ≥ R₀`;
2. On every `c` with `Renorm.InfiniteReturns c ∧ ¬Ample c`,
   `Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c`. -/
public theorem hidden_descent_chain_injective_period_tendsto_and_rimReturn_dichotomy :
    (∀ {c : ℂ}, c ∈ Periods.hidden →
      ∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
        ∀ H₀ : ↑components, ∃ H : ℕ → ↑components,
          H 0 = H₀ ∧
          Function.Injective H ∧
          (∀ k : ℕ, dist c (central (H (k + 1))).val < dist c (central (H k)).val) ∧
          (∃ L : ℝ, R₀ ≤ L ∧ Tendsto (fun k : ℕ => dist c (central (H k)).val) atTop (𝓝 L)) ∧
          Tendsto (fun k : ℕ => period (H k)) atTop atTop ∧
          Summable (fun k : ℕ =>
            (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀))) ∧
          Tendsto (fun k : ℕ => Surgery.Edge.radius (H k)) atTop (𝓝 0) ∧
          Tendsto (fun k : ℕ => jac (H k)) atTop atTop) ∧
    (∀ {c : ℂ}, Renorm.InfiniteReturns c → ¬Ample c →
      Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c) := by
  refine ⟨fun {c} hh => ?_, fun {c} hinf hnotA => Ramified.Landing.FullPull.failure_cases hinf hnotA⟩
  obtain ⟨R₀, hR₀, hdist_gt, hchain⟩ := hidden_iterated_parabola_descent_chain hh
  refine ⟨R₀, hR₀, hdist_gt, fun H₀ => ?_⟩
  obtain ⟨H, hH0, _hstep, hdec, hsum, hrad0, hjac⟩ := hchain H₀
  have hstrict : StrictAnti (fun k : ℕ => dist c (central (H k)).val) :=
    strictAnti_nat_of_succ_lt hdec
  have hInj : Function.Injective H := fun a b hab =>
    hstrict.injective (congrArg (fun V => dist c (central V).val) hab)
  have hlim : ∃ L : ℝ, R₀ ≤ L ∧ Tendsto (fun k : ℕ => dist c (central (H k)).val) atTop (𝓝 L) := by
    have hbdd : BddBelow (Set.range (fun k : ℕ => dist c (central (H k)).val)) :=
      ⟨R₀, by rintro _ ⟨k, rfl⟩; exact (hdist_gt (H k)).le⟩
    refine ⟨⨅ k : ℕ, dist c (central (H k)).val, ?_,
      tendsto_atTop_ciInf hstrict.antitone hbdd⟩
    exact le_ciInf fun k => (hdist_gt (H k)).le
  have hper_top : Tendsto (fun k : ℕ => period (H k)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    have hfin : ({k : ℕ | period (H k) ≤ N}).Finite := by
      have hsub : {k : ℕ | period (H k) ≤ N} ⊆ H ⁻¹' (Cluster.cutoff N : Set ↑components) := by
        intro k hk
        simpa [Set.mem_preimage, Finset.mem_coe, Cluster.mem_cutoff] using hk
      exact ((Cluster.cutoff N).finite_toSet.preimage hInj.injOn).subset hsub
    rcases hfin.bddAbove with ⟨M, hM⟩
    refine ⟨M + 1, fun k hk => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : k ∈ {k : ℕ | period (H k) ≤ N} := hlt.le
    have hle : k ≤ M := hM hmem
    omega
  exact ⟨H, hH0, hInj, hdec, hlim, hper_top, hsum, hrad0, hjac⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`):
Enriches all 5 open cells of `volume_infiniteReturns_eq_zero_iff_fivefold_hidden_descent_horizon_circuit_cells`
with the unconditional `RimReturn.FullPull.PersistentPairs c ∨ RimReturn.FullPull.Missing c`
dichotomy and the no-`Low` `Surgery.TwoScale` quadratic `Strip.weight` blowup, and upgrades
Cells 4–5 (`Periods.hidden`) with the injective divergent-period descent chain. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_twoscale_pressure_wholeproduct_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c) ∧
        (∀ {δ B : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            1 + Real.log (((n : ℝ) + 1) ^ 3) ≤ (Surgery.Crowd.times n H) ^ 2 →
              B * (Surgery.Crowd.times n H) ^ 2 <
                Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c) ∧
        (∀ {δ B : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            1 + Real.log (((n : ℝ) + 1) ^ 3) ≤ (Surgery.Crowd.times n H) ^ 2 →
              B * (Surgery.Crowd.times n H) ^ 2 <
                Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c) ∧
        (∀ {δ B : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ B →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            1 + Real.log (((n : ℝ) + 1) ^ 3) ≤ (Surgery.Crowd.times n H) ^ 2 →
              B * (Surgery.Crowd.times n H) ^ 2 <
                Surgery.Strip.weight c n ((1 + δ) * dist c (central H).val))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          ∀ H₀ : ↑components, ∃ H : ℕ → ↑components, H 0 = H₀ ∧ Function.Injective H ∧
            Tendsto (fun k : ℕ => period (H k)) atTop atTop ∧
            Tendsto (fun k : ℕ => jac (H k)) atTop atTop)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (Ramified.Landing.FullPull.PersistentPairs c ∨ Ramified.Landing.FullPull.Missing c) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          ∀ H₀ : ↑components, ∃ H : ℕ → ↑components, H 0 = H₀ ∧ Function.Injective H ∧
            Tendsto (fun k : ℕ => period (H k)) atTop atTop ∧
            Tendsto (fun k : ℕ => jac (H k)) atTop atTop)} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_hidden_descent_horizon_circuit_cells
  constructor
  · intro h0
    refine ⟨measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [hbase]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine measure_mono_null (fun c hc => ?_) h1
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, _⟩
      exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA,
        Ramified.Landing.FullPull.failure_cases hinf hnotA,
        fun hδ0 hδ1 hB =>
          (not_ample_twoScale_noLow_strip_weight_blowup hinf.exceptional_mem.2 hnotA hδ0 hδ1 hB).2⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA,
        Ramified.Landing.FullPull.failure_cases hinf hnotA,
        fun hδ0 hδ1 hB =>
          (not_ample_twoScale_noLow_strip_weight_blowup hinf.exceptional_mem.2 hnotA hδ0 hδ1 hB).2⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, huc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, _⟩
      exact ⟨hinf, hrem, huc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA,
        Ramified.Landing.FullPull.failure_cases hinf hnotA,
        fun hδ0 hδ1 hB =>
          (not_ample_twoScale_noLow_strip_weight_blowup hinf.exceptional_mem.2 hnotA hδ0 hδ1 hB).2⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnnr, hnexp, _⟩
      obtain ⟨R₀, hR₀, hdist_gt, hchain⟩ :=
        hidden_descent_chain_injective_period_tendsto_and_rimReturn_dichotomy.1 hhid
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnnr, hnexp,
        Ramified.Landing.FullPull.failure_cases hinf hnotA,
        ⟨R₀, hR₀, hdist_gt, fun H₀ => by
          obtain ⟨H, h0, hInj, _, _, hper, _, _, hjac⟩ := hchain H₀
          exact ⟨H, h0, hInj, hper, hjac⟩⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hhid, huc, hmse, hzd, hnotA, hsub, hnnr, hnexp, _⟩
      obtain ⟨R₀, hR₀, hdist_gt, hchain⟩ :=
        hidden_descent_chain_injective_period_tendsto_and_rimReturn_dichotomy.1 hhid
      exact ⟨hinf, hhid, huc, hmse, hzd, hnotA, hsub, hnnr, hnexp,
        Ramified.Landing.FullPull.failure_cases hinf hnotA,
        ⟨R₀, hR₀, hdist_gt, fun H₀ => by
          obtain ⟨H, h0, hInj, _, _, hper, _, _, hjac⟩ := hchain H₀
          exact ⟨H, h0, hInj, hper, hjac⟩⟩⟩

end
end MandelbrotArea.QuadTransferKoebeTwoScalePressureWholeProductBridge
