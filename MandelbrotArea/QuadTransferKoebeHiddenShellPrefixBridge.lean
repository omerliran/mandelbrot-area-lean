module

public import MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
public import MandelbrotArea.QuadTransferHiddenMultiplicativeHarnackBridge
public import MandelbrotArea.QuadTransferShellStripCircuitBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 137: Pointwise Not-Ample & Zero-Attracting-Density on Periods.hidden, Outer Spherical-Shell Packing on Cell 5, Sphere-Satellite Shape Lock on Cell 4, and PrefixPacking Lock on Cell 1

Building directly on Pass 136 (QuadTransferKoebeStrictInteriorShellBridge.lean):

1. **Original Theorem 1 (hidden_pointwise_not_ample_and_zero_attracting_density):**
   On EVERY c in Periods.hidden (pointwise, zero measure-theory loss):
   - not Ample c (via Renorm.Landing.ample_boundary since Periods.hidden <= interior M),
   - attracting cap ball c r = empty for all 0 < r <= infDist c M^c,
   - ZeroAttractingDensity c,
   - every Koebe ball ball (central U) (1 / (4 * jac U)) is disjoint from ball c (infDist c M^c).

2. **Original Theorem 2 (hidden_mandatoryShellEscape_outer_spherical_shell_packing):**
   On every c in Periods.hidden with UniformMicroscopicCascade c and MandatoryShellEscape c (Cell 5),
   for every K >= 2 there exists delta_1 > 0 and a strictly period-descending chain U : Fin (t+1) -> components
   whose pairwise-disjoint Koebe balls lie strictly in the outer spherical shell
   attracting cap {z | R_0 <= dist c z < (1 + 1/K) * (R_0 + delta_1)}, satisfying both the 1-D conformal-radius
   floor delta_1 / (2 * C_0) <= sum (jac (U i))^-1, the uniform Jacobian floor K / (4 * (R_0 + delta_1)) <= jac (U i),
   and the 2-D shell area packing bound.

3. **Original Theorem 3 (hidden_microscopicWindowPeer_sphere_satellite_and_shape_lock):**
   On every c in Periods.hidden with HasFixedScalePeer c (Cell 4), pointwise MicroscopicWindowPeer c,
   not Ample c, ZeroAttractingDensity c, sphere accumulation dist c (central (U k)) -> R_0 and
   dist c (central (D k)) -> R_0, Jacobian divergence jac (U k), jac (D k) -> inf,
   (score c (U k))^-1 + (score c (D k))^-1 -> 0, Perturbation.localTotal -> -2 * volume.real attracting,
   and full attracting-mass recovery volume.real (attracting cap Shape.attractors (U k)) -> volume.real attracting.

4. **Original Theorem 4 (strictInteriorMacroscopicWindowPeer_prefixPacking_lock):**
   On every c in exceptional with not Ample c and StrictInteriorMacroscopicWindowPeer c (Cell 1),
   Surgery.PrefixPacking.coverage forces eventual failure of Protected-bounded derivative growth
   along every strict-interior scale.

5. **Original Theorem 5 (volume_infiniteReturns_eq_zero_iff_fivefold_hidden_not_ample_cells):**
   Upgrades Pass 136's exact 5-cell equivalence so ALL FIVE cells carry not Ample c, and Cells 4 & 5
   on Periods.hidden carry pointwise ZeroAttractingDensity c and not Ample c.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge
open MandelbrotArea.QuadTransferKoebeDensityNullBridge
open MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
open MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
open MandelbrotArea.QuadTransferKoebeGainMarginBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge

/-- Original Theorem 1 (Cells 4 & 5 — Pointwise not Ample, Empty Attracting Core Ball,
ZeroAttractingDensity, and Koebe-Ball Disjointness on Periods.hidden). -/
public theorem hidden_pointwise_not_ample_and_zero_attracting_density
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    ¬Ample c ∧
    (∀ r : ℝ, 0 < r → r ≤ Metric.infDist c Mᶜ → attracting ∩ ball c r = ∅) ∧
    ZeroAttractingDensity c ∧
    (∀ U : ↑components,
      Disjoint (ball (central U).val (1 / (4 * jac U))) (ball c (Metric.infDist c Mᶜ))) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hball_sub : ball c (Metric.infDist c Mᶜ) ⊆ Periods.hidden := hmax.2.1
  have hnotA : ¬Ample c := fun hamp => (Renorm.Landing.ample_boundary hamp).2 hh.1
  have hdisj_attr : Disjoint attracting (ball c (Metric.infDist c Mᶜ)) := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    have hzH : z ∈ Periods.hidden := hball_sub hzB
    exact hzH.2 (subset_closure hzA)
  have hempty : ∀ r : ℝ, 0 < r → r ≤ Metric.infDist c Mᶜ → attracting ∩ ball c r = ∅ := by
    intro r _hr hrle
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzA hzB
    have hzB' : z ∈ ball c (Metric.infDist c Mᶜ) := Metric.ball_subset_ball hrle hzB
    exact Set.disjoint_left.mp hdisj_attr hzA hzB'
  have hzd : ZeroAttractingDensity c := by
    rw [ZeroAttractingDensity]
    refine tendsto_const_nhds.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) (Metric.infDist c Mᶜ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hR₀
    filter_upwards [hmem] with r ⟨hr0, hrlt⟩
    rw [hempty r hr0 hrlt.le, measureReal_empty, zero_div]
  have hkoebe_disj : ∀ U : ↑components,
      Disjoint (ball (central U).val (1 / (4 * jac U))) (ball c (Metric.infDist c Mᶜ)) := by
    intro U
    refine hdisj_attr.mono_left ?_
    intro z hz
    rw [← components_cover]
    exact Set.mem_iUnion.mpr ⟨U, (center_estimate U).1 hz⟩
  exact ⟨hnotA, hempty, hzd, hkoebe_disj⟩

/-- Original Theorem 2 (Cell 5 — Outer Spherical-Shell Packing on Periods.hidden with
UniformMicroscopicCascade and MandatoryShellEscape). -/
public theorem hidden_mandatoryShellEscape_outer_spherical_shell_packing
    {c : ℂ} (hh : c ∈ Periods.hidden)
    (humc : UniformMicroscopicCascade c) (hmse : MandatoryShellEscape c) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ K : ℝ, 2 ≤ K →
        ∃ (δ₁ : ℝ) (t : ℕ) (U : Fin (t + 1) → ↑components),
          0 < δ₁ ∧ 1 ≤ t ∧
          (∀ i j : Fin t, i ≠ j →
            Disjoint (ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc))))
              (ball (central (U j.castSucc)).val (1 / (4 * jac (U j.castSucc))))) ∧
          (∀ i : Fin t,
            ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc))) ⊆
              attracting ∩ {z : ℂ | Metric.infDist c Mᶜ ≤ dist c z ∧
                dist c z < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁)}) ∧
          δ₁ / (2 * C₀) ≤ ∑ i : Fin t, (jac (U i.castSucc))⁻¹ ∧
          (∀ i : Fin t, K / (4 * (Metric.infDist c Mᶜ + δ₁)) ≤ jac (U i.castSucc)) ∧
          (π / 16) * ∑ i : Fin t, (jac (U i.castSucc))⁻¹ ^ 2 ≤
            volume.real (attracting ∩ {z : ℂ | Metric.infDist c Mᶜ ≤ dist c z ∧
              dist c z < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁)}) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hkoebe_disj := (hidden_pointwise_not_ample_and_zero_attracting_density hh).2.2.2
  obtain ⟨_hddc, _C1, H, _hC1, _hscH, hdistH, _hdepth⟩ := humc
  obtain ⟨C₀, hC₀, hesc⟩ := hmse
  refine ⟨C₀, hC₀, fun K hK => ?_⟩
  obtain ⟨δ₁, hδ₁, hchain⟩ := hesc K hK
  have hH_near : ∀ᶠ k in atTop, dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁ / 2 :=
    hdistH.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := hH_near.exists
  have hk1 : dist c (central (H k)).val < Metric.infDist c Mᶜ + δ₁ := by linarith
  obtain ⟨t, U, ht1, hU0, _hlast_lo, _hlast_hi, hin, hper, hstep, _hjac_step, hrel, hsum⟩ :=
    hchain (H k) hk1
  have hper_inj : ∀ i j : Fin t, i ≠ j → U i.castSucc ≠ U j.castSucc := by
    intro i j hij heq
    have hstrict : StrictAnti (fun a : Fin (t + 1) => period (U a)) :=
      Fin.strictAnti_iff_succ_lt.mpr fun a => hper a
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hlt' : i.castSucc < j.castSucc := hlt
      exact (hstrict hlt').ne (congrArg period heq).symm
    · have hgt' : j.castSucc < i.castSucc := hgt
      exact (hstrict hgt').ne (congrArg period heq)
  have hdisj : ∀ i j : Fin t, i ≠ j →
      Disjoint (ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc))))
        (ball (central (U j.castSucc)).val (1 / (4 * jac (U j.castSucc)))) := by
    intro i j hij
    exact (components_disjoint (U i.castSucc).property (U j.castSucc).property
      (fun heq => hper_inj i j hij (Subtype.ext heq))).mono (center_estimate _).1 (center_estimate _).1
  have hjac_lb : ∀ i : Fin t, K / (4 * (Metric.infDist c Mᶜ + δ₁)) ≤ jac (U i.castSucc) := by
    intro i
    have hjac_pos : 0 < jac (U i.castSucc) := jac_pos (U i.castSucc)
    have h1 : 1 / 4 ≤ dist (central (U i.succ)).val (central (U i.castSucc)).val * jac (U i.castSucc) :=
      (hstep i).1
    have h2 : dist (central (U i.succ)).val (central (U i.castSucc)).val ≤
        (1 / K) * dist c (central (U i.castSucc)).val := hrel i
    have h3 : dist c (central (U i.castSucc)).val < Metric.infDist c Mᶜ + δ₁ := hin i
    have h4 : dist (central (U i.succ)).val (central (U i.castSucc)).val ≤
        (1 / K) * (Metric.infDist c Mᶜ + δ₁) := by
      have hKpos : 0 < K := by linarith
      nlinarith
    have h5 : 1 / 4 ≤ (1 / K) * (Metric.infDist c Mᶜ + δ₁) * jac (U i.castSucc) :=
      h1.trans (mul_le_mul_of_nonneg_right h4 hjac_pos.le)
    rw [div_le_iff₀ (by positivity)]
    have hKpos : 0 < K := by linarith
    have hmul := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * K)
    have hrhs : 4 * K * ((1 / K) * (Metric.infDist c Mᶜ + δ₁) * jac (U i.castSucc)) =
        4 * (Metric.infDist c Mᶜ + δ₁) * jac (U i.castSucc) := by field_simp [hKpos.ne']
    linarith
  have hsub : ∀ i : Fin t,
      ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc))) ⊆
        attracting ∩ {z : ℂ | Metric.infDist c Mᶜ ≤ dist c z ∧
          dist c z < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁)} := by
    intro i z hz
    refine ⟨?_, ?_, ?_⟩
    · rw [← components_cover]
      exact Set.mem_iUnion.mpr ⟨U i.castSucc, (center_estimate (U i.castSucc)).1 hz⟩
    · by_contra hlt
      push Not at hlt
      have hzB : z ∈ ball c (Metric.infDist c Mᶜ) := by rw [Metric.mem_ball, dist_comm]; exact hlt
      exact Set.disjoint_left.mp (hkoebe_disj (U i.castSucc)) hz hzB
    · have hjac_pos : 0 < jac (U i.castSucc) := jac_pos (U i.castSucc)
      have hrad : 1 / (4 * jac (U i.castSucc)) ≤ (1 / K) * (Metric.infDist c Mᶜ + δ₁) := by
        have hlb := hjac_lb i
        have hKpos : 0 < K := by linarith
        rw [div_le_iff₀ (by positivity)] at hlb
        rw [div_le_iff₀ (by positivity)]
        have hrew : (1 / K) * (Metric.infDist c Mᶜ + δ₁) * (4 * jac (U i.castSucc)) =
            (jac (U i.castSucc) * (4 * (Metric.infDist c Mᶜ + δ₁))) / K := by ring
        rw [hrew, le_div_iff₀ hKpos]
        linarith
      have hz' : dist (central (U i.castSucc)).val z < 1 / (4 * jac (U i.castSucc)) := by
        rw [dist_comm]; exact Metric.mem_ball.mp hz
      have htri := dist_triangle c (central (U i.castSucc)).val z
      have hin_i := hin i
      linarith
  have hsum_lb : δ₁ / (2 * C₀) ≤ ∑ i : Fin t, (jac (U i.castSucc))⁻¹ := by
    have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
    rw [div_le_iff₀ (by positivity)]
    linarith
  have harea : (π / 16) * ∑ i : Fin t, (jac (U i.castSucc))⁻¹ ^ 2 ≤
      volume.real (attracting ∩ {z : ℂ | Metric.infDist c Mᶜ ≤ dist c z ∧
        dist c z < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁)}) := by
    set S : Set ℂ := attracting ∩ {z : ℂ | Metric.infDist c Mᶜ ≤ dist c z ∧
      dist c z < (1 + 1 / K) * (Metric.infDist c Mᶜ + δ₁)}
    have hS_fin : volume S ≠ ⊤ :=
      measure_ne_top_of_subset (Set.inter_subset_left.trans all_subset) Interior.finite_M
    have hU_sub : (⋃ i ∈ (Finset.univ : Finset (Fin t)),
        ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc)))) ⊆ S :=
      Set.iUnion₂_subset fun i _ => hsub i
    have hmono := measureReal_mono hU_sub hS_fin
    have hbiUnion : volume.real (⋃ i ∈ (Finset.univ : Finset (Fin t)),
        ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc)))) =
        ∑ i : Fin t, volume.real (ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc)))) := by
      rw [measureReal_biUnion_finset]
      · intro i _ j _ hij; exact hdisj i j hij
      · intro i _; exact measurableSet_ball
    have hvol_eq : ∑ i : Fin t,
        volume.real (ball (central (U i.castSucc)).val (1 / (4 * jac (U i.castSucc)))) =
        (π / 16) * ∑ i : Fin t, (jac (U i.castSucc))⁻¹ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hjac_pos : 0 < jac (U i.castSucc) := jac_pos (U i.castSucc)
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp [hjac_pos.ne']
      ring
    linarith
  exact ⟨δ₁, t, U, hδ₁, ht1, hdisj, hsub, hsum_lb, hjac_lb, harea⟩

/-- Original Theorem 3 (Cell 4 — Pointwise Sphere-Satellite & Baby-Mandelbrot Shape Lock on
Periods.hidden with HasFixedScalePeer). -/
public theorem hidden_microscopicWindowPeer_sphere_satellite_and_shape_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) (hpeer : HasFixedScalePeer c) :
    MicroscopicWindowPeer c ∧ ¬Ample c ∧ ZeroAttractingDensity c ∧
    ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => dist c (central (D k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
      Tendsto (fun k => jac (U k)) atTop atTop ∧
      Tendsto (fun k => jac (D k)) atTop atTop ∧
      Tendsto (fun k => (score c (U k))⁻¹ + (score c (D k))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.localTotal (U k)) atTop
        (𝓝 (-2 * (volume.real attracting : ℂ))) ∧
      Tendsto (fun k => volume.real (attracting ∩ Punctures.Shape.attractors (U k))) atTop
        (𝓝 (volume.real attracting)) := by
  have hpt := hidden_pointwise_not_ample_and_zero_attracting_density hh
  have hmic : MicroscopicWindowPeer c :=
    ((hidden_not_macroscopicWindowPeer_and_microscopic_collapse hh).2 hpeer).1
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  obtain ⟨U', D', r', hwin', hrjac', _harea', _hsc', _hvol', _hatom', _hsum', hD', hdistU'⟩ := hpeer
  have hjacU' : Tendsto (fun k => jac (U' k)) atTop atTop := by
    have hR₀_pos : 0 < Metric.infDist c Mᶜ := hR₀
    -- From r' * jac -> inf and r' -> 0? Wait: use volume.real (U' k) / d^2 -> 0 and jac^2 * volume -> 3pi/2:
    rw [tendsto_atTop_atTop]
    intro M₀
    have h1 : Tendsto (fun k => jac (U' k) ^ 2 * volume.real (U' k).val) atTop (𝓝 (3 * π / 2)) := _harea'
    have h2 : Tendsto (fun k => volume.real (U' k).val / dist c (central (U' k)).val ^ 2) atTop (𝓝 0) := _hvol'
    have h3 : Tendsto (fun k => dist c (central (U' k)).val ^ 2) atTop (𝓝 (Metric.infDist c Mᶜ ^ 2)) :=
      hdistU'.pow 2
    have hvol0 : Tendsto (fun k => volume.real (U' k).val) atTop (𝓝 0) := by
      have hmul := h2.mul h3
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hdistU'.eventually (lt_mem_nhds (half_lt_self hR₀))] with k hk
      have hpos : 0 < dist c (central (U' k)).val := (half_pos hR₀).trans hk
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')
    have hpos_pi : 0 < 3 * π / 2 := by positivity
    have hev1 : ∀ᶠ k in atTop, π < jac (U' k) ^ 2 * volume.real (U' k).val :=
      h1.eventually (lt_mem_nhds (by linarith [Real.pi_pos]))
    have hB : 0 < π / (max M₀ 1) ^ 2 := by positivity
    have hev2 : ∀ᶠ k in atTop, volume.real (U' k).val < π / (max M₀ 1) ^ 2 :=
      hvol0.eventually (gt_mem_nhds hB)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨ha, hb⟩ := hN k hk
    have hvpos : 0 < volume.real (U' k).val := component_area_pos (U' k)
    have hjpos : 0 < jac (U' k) := jac_pos (U' k)
    have hsq : (max M₀ 1) ^ 2 < jac (U' k) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hb (sq_pos_of_pos hjpos)
      have hrew : jac (U' k) ^ 2 * (π / (max M₀ 1) ^ 2) = (jac (U' k) ^ 2 / (max M₀ 1) ^ 2) * π := by ring
      rw [hrew] at hmul
      have hlt : π < (jac (U' k) ^ 2 / (max M₀ 1) ^ 2) * π := ha.trans hmul
      have h1lt : 1 < jac (U' k) ^ 2 / (max M₀ 1) ^ 2 := by nlinarith [Real.pi_pos]
      rwa [one_lt_div (by positivity)] at h1lt
    have hltM : max M₀ 1 < jac (U' k) := by nlinarith [le_max_right M₀ 1]
    exact (le_max_left M₀ 1).trans hltM.le
  have hjacD' : Tendsto (fun k => jac (D' k)) atTop atTop := by
    have hcost : 0 < 4 * (Double.cost + 1) := by
      obtain ⟨k, hk⟩ := hD'.exists
      linarith [hk.2.1.trans_lt hk.2.2.1]
    rw [tendsto_atTop_atTop]
    intro M₀
    have hev := (hjacU'.eventually (eventually_ge_atTop (4 * (Double.cost + 1) * M₀))).and hD'
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := hN k hk
    nlinarith [h2.2.2.2]
  have hDU_zero : Tendsto (fun k => dist (central (D' k)).val (central (U' k)).val) atTop (𝓝 0) := by
    have hcost : 0 < Double.cost + 1 := by
      obtain ⟨k, hk⟩ := hD'.exists
      linarith [hk.2.1.trans_lt hk.2.2.1]
    have hinv0 : Tendsto (fun k => (Double.cost + 1) / jac (U' k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hjacU'
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv0
    filter_upwards [hD'] with k hk
    rw [le_div_iff₀ (jac_pos (U' k))]
    exact hk.2.2.1.le
  have hdistD' : Tendsto (fun k => dist c (central (D' k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hbd : Tendsto (fun k => ‖dist c (central (U' k)).val - Metric.infDist c Mᶜ‖ +
        dist (central (D' k)).val (central (U' k)).val) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hdistU').add hDU_zero
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbd
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have ht1 := dist_triangle c (central (U' k)).val (central (D' k)).val
    have ht2 := dist_triangle c (central (D' k)).val (central (U' k)).val
    rw [dist_comm (central (U' k)).val (central (D' k)).val] at ht1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (dist c (central (U' k)).val - Metric.infDist c Mᶜ)]
    · linarith [le_abs_self (dist c (central (U' k)).val - Metric.infDist c Mᶜ)]
  have hscU_top : Tendsto (fun k => score c (U' k)) atTop atTop := by
    have hprod : Tendsto (fun k => dist c (central (U' k)).val * jac (U' k)) atTop atTop :=
      Tendsto.pos_mul_atTop hR₀ hdistU' hjacU'
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hprod
  have hscD_top : Tendsto (fun k => score c (D' k)) atTop atTop := by
    have hprod : Tendsto (fun k => dist c (central (D' k)).val * jac (D' k)) atTop atTop :=
      Tendsto.pos_mul_atTop hR₀ hdistD' hjacD'
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hprod
  have hsc_inv0 : Tendsto (fun k => (score c (U' k))⁻¹ + (score c (D' k))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hscU_top).add (tendsto_inv_atTop_zero.comp hscD_top)
  have hloc' : Tendsto (fun k => Perturbation.localTotal (U' k)) atTop
      (𝓝 (-2 * (volume.real attracting : ℂ))) := by
    have h : Tendsto (fun k => Perturbation.localTotal (U' k)) atTop (𝓝 Shape.radialTotal) :=
      (Perturbation.unweighted hwin' hrjac').2
    rwa [Shape.radial_eq] at h
  have hdef' : Tendsto (fun k => volume.real (attracting \ Punctures.Shape.attractors (U' k))) atTop (𝓝 0) :=
    Punctures.Shape.deficit hwin' hrjac'
  have hattr_fin : volume attracting ≠ ⊤ :=
    measure_ne_top_of_subset all_subset Interior.finite_M
  have hinter_lim' :
      Tendsto (fun k => volume.real (attracting ∩ Punctures.Shape.attractors (U' k))) atTop
        (𝓝 (volume.real attracting)) := by
    have hsub : Tendsto
        (fun k => volume.real attracting - volume.real (attracting \ Punctures.Shape.attractors (U' k)))
        atTop (𝓝 (volume.real attracting - 0)) := tendsto_const_nhds.sub hdef'
    rw [sub_zero] at hsub
    refine hsub.congr fun k => ?_
    have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := attracting)
      (Punctures.Shape.attractors_measurable (U' k)) hattr_fin
    linarith
  exact ⟨hmic, hpt.1, hpt.2.2.1, U', D', r', hwin', hdistU', hdistD', hjacU', hjacD',
    hsc_inv0, hloc', hinter_lim'⟩

/-- Original Theorem 4 (Cell 1 — Strict-Interior Macroscopic-Window PrefixPacking Lock):
On every c in exceptional with not Ample c and StrictInteriorMacroscopicWindowPeer c,
for every B >= 1 and A >= 1, Surgery.PrefixPacking.coverage forces eventual failure of
Protected-bounded derivative growth at every strict-interior scale. -/
public theorem strictInteriorMacroscopicWindowPeer_prefixPacking_lock
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
      ∀ (B A : ℝ), 1 ≤ B → 1 ≤ A →
        ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ∀ i j : ℕ, i + 1 + j = period (U k) - 1 →
            Surgery.PrefixPacking.Protected c i j B →
            ∃ l ≤ j, A * ‖dyn c (i + 1)‖ * ‖dyn c l‖ < ‖dyn c (period (U k) - 1)‖ := by
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hper (b + 1)
      exact ⟨N, fun k hk => by have := hN k hk; omega⟩
  have hgain_ev : ∀ᶠ k in atTop,
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      ε ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hp2 hrpos hmarg
    have h1ε : 0 < 1 + ε := by linarith
    have hdist : dist c (central (U k)).val < 4 * r k := by
      have hlt : 4 / (1 + ε) < 4 := by rw [div_lt_iff₀ h1ε]; linarith
      nlinarith
    have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) := by
      intro t ht i hi
      have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
        rw [Metric.mem_ball] at ht ⊢
        have htri := dist_triangle t c (central (U k)).val
        linarith
      exact hwk.free t ht_in i hi
    set n : ℕ := period (U k) - 1
    have hprox_prev : 4 * r k ≤ Contacts.proximity c (n - 1) := by
      by_contra hlt
      push Not at hlt
      have hspec := (Contacts.closest_spec c (n - 1)).1
      have hG_per : period (Contacts.closest c (n - 1)) ≤ n := by omega
      have hG_in : (central (Contacts.closest c (n - 1))).val ∈ ball c (4 * r k) := by
        rw [Metric.mem_ball, dist_comm]; exact hlt
      have hG_pos : 0 < period (Contacts.closest c (n - 1)) := period_pos _
      exact hcl (central (Contacts.closest c (n - 1))).val hG_in
        (period (Contacts.closest c (n - 1)) - 1) (by omega) (central_hit _).hit
    have hprox_cur : Contacts.proximity c n ≤ dist c (central (U k)).val :=
      (Contacts.closest_spec c n).2 (U k) (by omega)
    have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hexc.2 n
    have hdist_pos : 0 < dist c (central (U k)).val := center_dist_pos hexc.2 (U k)
    have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n := by
      rw [Contacts.gain]
      have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c n :=
        div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
      have hdiv2 : 4 * r k / Contacts.proximity c n ≤ Contacts.proximity c (n - 1) / Contacts.proximity c n :=
        div_le_div_of_nonneg_right hprox_prev hprox_pos.le
      linarith
    have hratio : 1 + ε ≤ 4 * r k / dist c (central (U k)).val := by
      rw [le_div_iff₀ hdist_pos]
      have hmul := mul_le_mul_of_nonneg_left hmarg h1ε.le
      have hrew : (1 + ε) * (4 / (1 + ε) * r k) = 4 * r k := by field_simp [h1ε.ne']
      linarith
    linarith
  refine ⟨ε, U, r, hε, hwin, hr0, hper, hfreq, fun B A hB hA => ?_⟩
  have hpp_ev : ∀ᶠ m : ℕ in atTop,
      ε ≤ Contacts.gain c m → ∀ i j : ℕ, i + 1 + j = m →
        Surgery.PrefixPacking.Protected c i j B →
        ∃ l ≤ j, A * ‖dyn c (i + 1)‖ * ‖dyn c l‖ < ‖dyn c m‖ := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    apply hnotA
    refine Surgery.PrefixPacking.coverage hexc.2 hε hB hA ?_
    refine hnot.mono fun m hm => ?_
    push Not at hm
    exact hm
  filter_upwards [hgain_ev, hper_sub.eventually hpp_ev] with k hgk hpk hrpos hmarg
  exact hpk (hgk hrpos hmarg)

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for volume {c | InfiniteReturns c} = 0):
Equips ALL FIVE cells with not Ample c, and equips Cells 4 & 5 on Periods.hidden pointwise with
ZeroAttractingDensity c and not Ample c. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_not_ample_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_strict_interior_shell_cells]
  have hcell4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hpeer, hmic⟩
      have hpt := hidden_pointwise_not_ample_and_zero_attracting_density hh
      exact ⟨hinf, hh, hpeer, hmic, hpt.2.2.1, hpt.1⟩
    · rintro ⟨hinf, hh, hpeer, hmic, _, _⟩
      exact ⟨hinf, hh, hpeer, hmic⟩
  have hcell5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse⟩
      have hpt := hidden_pointwise_not_ample_and_zero_attracting_density hh
      exact ⟨hinf, hh, humc, hmse, hpt.2.2.1, hpt.1⟩
    · rintro ⟨hinf, hh, humc, hmse, _, _⟩
      exact ⟨hinf, hh, humc, hmse⟩
  rw [hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge
