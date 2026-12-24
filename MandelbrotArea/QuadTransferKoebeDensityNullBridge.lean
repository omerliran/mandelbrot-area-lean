module

public import MandelbrotArea.QuadTransferDyadicKoebeChainBridge
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 131: Lebesgue Zero-Attracting-Density, Quantitative ℓ² Koebe-Packing Elimination, and Pointwise Window-Radius Collapse

We combine Lebesgue density on `exceptional` with Pass 130's dyadic Koebe chains (Front B)
and compactness + `Shape.Window` peer exclusion on `HasFixedScalePeer` (Front A):

1. **Original Theorem 1 (`ae_zero_attracting_density_of_exceptional`):**
   For Lebesgue-a.e. `c ∈ exceptional`, the attracting hyperbolic interior has vanishing Lebesgue
   density at `c`: `volume.real (attracting ∩ ball c r) / (π * r ^ 2) → 0` as `r → 0⁺`.
   Hence `volume {c | InfiniteReturns c ∧ ¬ZeroAttractingDensity c} = 0`.

2. **Original Theorem 2 (`dyadic_koebe_chain_l2_and_length_density_bound`):**
   For EVERY strictly period-descending Koebe chain `V : Fin (m + 1) → ↑components` inside
   `closedBall c (2 * r)` with `1 / 4 ≤ dist (central (V i.succ)) (central (V i.castSucc)) * jac (V i.castSucc)`:
   - every Koebe ball `B_i = ball (central (V i.castSucc)) (1 / (4 * jac (V i.castSucc)))`
     lies in `attracting ∩ ball c (6 * r)` and the `m` balls are pairwise disjoint;
   - exact `ℓ²` packing bound:
     `∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤ 576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))`;
   - exact Cauchy–Schwarz chain-length and max-radius bounds:
     `1 / (2304 * C₀ ^ 2 * (m : ℝ)) ≤ volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)`
     and `∀ i, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤ 576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))`.

3. **Original Theorem 3 (`boundedLength_and_positiveL2_dyadicKoebeChain_null`):**
   Unconditional measure-zero elimination of BOTH `BoundedLengthDyadicChain` and `PositiveL2KoebeChain`
   on `Renorm.InfiniteReturns`:
   - `BoundedLengthDyadicChain c → PositiveL2KoebeChain c`,
   - `ZeroAttractingDensity c → ¬PositiveL2KoebeChain c`,
   - `volume {c | InfiniteReturns c ∧ PositiveL2KoebeChain c} = 0`,
   - `volume {c | InfiniteReturns c ∧ BoundedLengthDyadicChain c} = 0`.

4. **Original Theorem 4 (`hasFixedScalePeer_window_radius_tendsto_zero`):**
   Pointwise unconditional Front-A rigidity: on EVERY `HasFixedScalePeer c` (both on
   `remainingBoundary` and on `Periods.hidden`), there exist witnessing sequences `U, D, r`
   such that `Tendsto (fun k => jac (U k)) atTop atTop` AND `Tendsto r atTop (𝓝 0)`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fourfold_vanishingL2_cells`):**
   Sharpens Pass 130's exact 4-cell decomposition of `volume {c | InfiniteReturns c} = 0`,
   unconditionally upgrading the `remainingBoundary` cascade cell from `DyadicKoebeChain`
   to `VanishingL2DyadicKoebeChain`.
-/

namespace MandelbrotArea.QuadTransferKoebeDensityNullBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge

/-- Vanishing Lebesgue density of the attracting hyperbolic interior at parameter `c`. -/
@[expose] public def ZeroAttractingDensity (c : ℂ) : Prop :=
  Tendsto (fun r : ℝ => volume.real (attracting ∩ ball c r) / (π * r ^ 2)) (𝓝[>] 0) (𝓝 0)

/-- Positive `ℓ²` Koebe-mass chains at arbitrarily small scales around `c`. -/
@[expose] public def PositiveL2KoebeChain (c : ℂ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (r : ℝ) (m : ℕ) (V : Fin (m + 1) → ↑components),
      0 < r ∧ r < δ ∧ 1 ≤ m ∧
      (∀ i : Fin (m + 1), dist c (central (V i)).val ≤ 2 * r) ∧
      (∀ i : Fin m, period (V i.succ) < period (V i.castSucc)) ∧
      (∀ i : Fin m,
        1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc)) ∧
      η ≤ ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2

/-- Bounded-length dyadic Koebe chains at arbitrarily small scales around `c`. -/
@[expose] public def BoundedLengthDyadicChain (c : ℂ) : Prop :=
  ∃ (C₀ : ℝ) (M : ℕ), 1 ≤ C₀ ∧ 1 ≤ M ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (r : ℝ) (m : ℕ) (V : Fin (m + 1) → ↑components),
      0 < r ∧ r < δ ∧ 1 ≤ m ∧ m ≤ M ∧
      (∀ i : Fin (m + 1), dist c (central (V i)).val ≤ 2 * r) ∧
      (∀ i : Fin m, period (V i.succ) < period (V i.castSucc)) ∧
      (∀ i : Fin m,
        1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc)) ∧
      r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹

/-- Upgraded dyadic Koebe chain regime with vanishing attracting density and vanishing `ℓ²` Koebe mass. -/
@[expose] public def VanishingL2DyadicKoebeChain (c : ℂ) : Prop :=
  DyadicKoebeChain c ∧ ZeroAttractingDensity c ∧ ¬PositiveL2KoebeChain c

private lemma sq_sum_le_card_mul_sum_sq_fin' {m : ℕ} (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, f i ^ 2 := by
  have hnn : (0 : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
      2 * (m : ℝ) * (∑ i : Fin m, f i ^ 2) - 2 * (∑ i : Fin m, f i) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
        (m : ℝ) * f i ^ 2 - (2 * f i) * (∑ j : Fin m, f j) + ∑ j : Fin m, f j ^ 2 := by
      intro i
      have hsq : ∀ j : Fin m, (f i - f j) ^ 2 = f i ^ 2 - (2 * f i) * f j + f j ^ 2 := fun j => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i : Fin m, 2 * f i = 2 * ∑ i : Fin m, f i := (Finset.mul_sum ..).symm
    rw [h2]
    ring
  linarith

private lemma measurableSet_exceptional : MeasurableSet exceptional := by
  have hM : MeasurableSet M := (M_eq_multibrot ▸ isCompact_multibrot.isClosed).measurableSet
  exact hM.diff attracting_open.measurableSet

private lemma disjoint_exceptional_attracting : Disjoint exceptional attracting := by
  rw [Set.disjoint_left]
  intro x hx
  exact hx.2

/-- Original Theorem 1 (Lebesgue Zero-Attracting-Density on `exceptional` and `InfiniteReturns`):
For Lebesgue-a.e. `c ∈ exceptional`, `volume.real (attracting ∩ ball c r) / (π * r ^ 2) → 0`
as `r → 0⁺`; hence `volume {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ZeroAttractingDensity c} = 0`. -/
public theorem ae_zero_attracting_density_of_exceptional :
    (∀ᵐ c : ℂ ∂volume, c ∈ exceptional → ZeroAttractingDensity c) ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ZeroAttractingDensity c} = 0 := by
  have hdens := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℂ) exceptional 1
  have hae : ∀ᵐ c : ℂ ∂volume, c ∈ exceptional → ZeroAttractingDensity c := by
    rw [ae_restrict_iff' measurableSet_exceptional] at hdens
    filter_upwards [hdens] with c hc hcex
    unfold ZeroAttractingDensity
    have hr_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have hw : ∀ᶠ r : ℝ in 𝓝[>] 0, c ∈ closedBall c (1 * r) :=
      hr_pos.mono fun r hr => by
        rw [Metric.mem_closedBall, dist_self]
        linarith
    have hlim_enn : Tendsto (fun r : ℝ => volume (exceptional ∩ closedBall c r) /
        volume (closedBall c r)) (𝓝[>] 0) (𝓝 1) :=
      hc hcex (fun _ => c) id tendsto_id hw
    have hlim_real : Tendsto (fun r : ℝ =>
        volume.real (exceptional ∩ closedBall c r) / (π * r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have htoReal : Tendsto (fun r : ℝ => (volume (exceptional ∩ closedBall c r) /
          volume (closedBall c r)).toReal) (𝓝[>] 0) (𝓝 (1 : ℝ≥0∞).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim_enn
      simp only [ENNReal.toReal_one] at htoReal
      refine htoReal.congr' (hr_pos.mono fun r hr => ?_)
      dsimp only
      rw [ENNReal.toReal_div, measureReal_def, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
        ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm (r ^ 2) π]
    have hsub : Tendsto (fun r : ℝ =>
        1 - volume.real (exceptional ∩ closedBall c r) / (π * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_real
      rwa [sub_self] at h
    refine squeeze_zero' (hr_pos.mono fun r hr => ?_) (hr_pos.mono fun r hr => ?_) hsub
    · exact div_nonneg measureReal_nonneg (by positivity)
    · have hdisj : Disjoint (exceptional ∩ closedBall c r) (attracting ∩ ball c r) :=
        disjoint_exceptional_attracting.mono Set.inter_subset_left Set.inter_subset_left
      have hmeas2 : MeasurableSet (attracting ∩ ball c r) :=
        attracting_open.measurableSet.inter measurableSet_ball
      have hsub_cb : (exceptional ∩ closedBall c r) ∪ (attracting ∩ ball c r) ⊆
          closedBall c r :=
        Set.union_subset Set.inter_subset_right
          (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
      have hvol_sum : volume (exceptional ∩ closedBall c r) +
          volume (attracting ∩ ball c r) ≤ volume (closedBall c r) := by
        rw [← measure_union hdisj hmeas2]
        exact measure_mono hsub_cb
      have hfin_cb : volume (closedBall c r) ≠ ⊤ := measure_closedBall_lt_top.ne
      have hfin1 : volume (exceptional ∩ closedBall c r) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_cb (measure_mono Set.inter_subset_right)
      have hfin2 : volume (attracting ∩ ball c r) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_cb
          (measure_mono (Set.inter_subset_right.trans Metric.ball_subset_closedBall))
      have hreal_sum : volume.real (exceptional ∩ closedBall c r) +
          volume.real (attracting ∩ ball c r) ≤ π * r ^ 2 := by
        have h1 := ENNReal.toReal_mono hfin_cb hvol_sum
        rw [ENNReal.toReal_add hfin1 hfin2, Complex.volume_closedBall,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
          ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm (r ^ 2) π] at h1
        simpa [measureReal_def] using h1
      have hden : 0 < π * r ^ 2 := by positivity
      rw [le_sub_iff_add_le, ← add_div, div_le_one hden, add_comm]
      exact hreal_sum
  refine ⟨hae, ?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with c hc hmem
  exact hmem.2 (hc hmem.1.exceptional_mem)

/-- Original Theorem 2 (Quantitative `ℓ²` Koebe-Packing and Cauchy–Schwarz Chain-Length Density Bounds):
For ANY strictly period-descending Koebe chain `V : Fin (m + 1) → ↑components` inside
`closedBall c (2 * r)` with `1 / 4 ≤ dist (central (V i.succ)) (central (V i.castSucc)) * jac (V i.castSucc)`:
- all `m` Koebe balls `B_i = ball (central (V i.castSucc)) (1 / (4 * jac (V i.castSucc)))`
  are pairwise disjoint subsets of `attracting ∩ ball c (6 * r)`;
- `∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤ 576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))`;
- if moreover `r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹` with `1 ≤ C₀` and `1 ≤ m`, then
  `1 / (2304 * C₀ ^ 2 * (m : ℝ)) ≤ volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)`. -/
public theorem dyadic_koebe_chain_l2_and_length_density_bound
    {c : ℂ} {r : ℝ} (hr : 0 < r) {m : ℕ} (V : Fin (m + 1) → ↑components)
    (hin : ∀ i : Fin (m + 1), dist c (central (V i)).val ≤ 2 * r)
    (hper : ∀ i : Fin m, period (V i.succ) < period (V i.castSucc))
    (hsep : ∀ i : Fin m,
      1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc)) :
    (∀ i : Fin m,
      ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))) ⊆
        attracting ∩ ball c (6 * r)) ∧
    Pairwise (fun i j : Fin m =>
      Disjoint
        (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))))
        (ball (central (V j.castSucc)).val (1 / (4 * jac (V j.castSucc))))) ∧
    ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤
      576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) ∧
    (∀ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤
      576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))) ∧
    (∀ {C₀ : ℝ}, 1 ≤ C₀ → 1 ≤ m →
      r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ →
      1 / (2304 * C₀ ^ 2 * (m : ℝ)) ≤
        volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) := by
  have hper_anti : ∀ {a b : Fin (m + 1)}, a < b → period (V b) < period (V a) := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d + 1 < m + 1),
        period (V ⟨k + d + 1, hk⟩) < period (V ⟨k, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have h := hper ⟨k, by omega⟩
        exact h
      | succ d ih =>
        intro k hk
        have h1 : period (V ⟨k + d + 1 + 1, hk⟩) < period (V ⟨k + d + 1, by omega⟩) :=
          hper ⟨k + d + 1, by omega⟩
        exact h1.trans (ih k (by omega))
    have hlt : a.val < b.val := hab
    have hres := hstep (b.val - a.val - 1) a.val (by omega)
    have hb_eq : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin (m + 1)) = b :=
      Fin.ext (by dsimp; omega)
    have ha_eq : (⟨a.val, by omega⟩ : Fin (m + 1)) = a := Fin.ext rfl
    rwa [hb_eq, ha_eq] at hres
  have hsub_all : ∀ i : Fin m,
      ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))) ⊆
        attracting ∩ ball c (6 * r) := by
    intro i z hz
    have hballU : ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))) ⊆
        (V i.castSucc).val := (center_estimate (V i.castSucc)).1
    have hz_attr : z ∈ attracting := by
      rw [← components_cover]
      exact Set.mem_iUnion.mpr ⟨V i.castSucc, hballU hz⟩
    have hjac : 0 < jac (V i.castSucc) := jac_pos (V i.castSucc)
    have hrad_le : 1 / (4 * jac (V i.castSucc)) ≤ 4 * r := by
      have h1 : 1 / (4 * jac (V i.castSucc)) ≤
          dist (central (V i.succ)).val (central (V i.castSucc)).val := by
        rw [div_le_iff₀ (by positivity : 0 < 4 * jac (V i.castSucc))]
        linarith [hsep i]
      have htri : dist (central (V i.succ)).val (central (V i.castSucc)).val ≤
          dist (central (V i.succ)).val c + dist c (central (V i.castSucc)).val :=
        dist_triangle _ c _
      rw [dist_comm (central (V i.succ)).val c] at htri
      linarith [hin i.succ, hin i.castSucc]
    have hz_ball : z ∈ ball c (6 * r) := by
      rw [Metric.mem_ball, dist_comm]
      have htri : dist c z ≤ dist c (central (V i.castSucc)).val +
          dist (central (V i.castSucc)).val z := dist_triangle _ _ _
      have hz' : dist (central (V i.castSucc)).val z < 1 / (4 * jac (V i.castSucc)) := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hz
      linarith [hin i.castSucc]
    exact ⟨hz_attr, hz_ball⟩
  have hpair : Pairwise (fun i j : Fin m =>
      Disjoint
        (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))))
        (ball (central (V j.castSucc)).val (1 / (4 * jac (V j.castSucc))))) := by
    intro i j hij
    have hne : V i.castSucc ≠ V j.castSucc := by
      intro heq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp := hper_anti (show i.castSucc < j.castSucc from hlt)
        rw [heq] at hp
        exact lt_irrefl _ hp
      · have hp := hper_anti (show j.castSucc < i.castSucc from hgt)
        rw [heq] at hp
        exact lt_irrefl _ hp
    have hdisj : Disjoint (V i.castSucc).val (V j.castSucc).val :=
      components_disjoint (V i.castSucc).property (V j.castSucc).property
        (fun e => hne (Subtype.ext e))
    exact hdisj.mono (center_estimate (V i.castSucc)).1 (center_estimate (V j.castSucc)).1
  have hvol_sum_le :
      ∑ i : Fin m, volume.real (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) ≤
        volume.real (attracting ∩ ball c (6 * r)) := by
    have hB_meas : ∀ i : Fin m,
        MeasurableSet (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) :=
      fun _ => measurableSet_ball
    have hU_sub : (⋃ i ∈ (Finset.univ : Finset (Fin m)),
        ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) ⊆
          attracting ∩ ball c (6 * r) := by
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hz
      obtain ⟨i, hi⟩ := hz
      exact hsub_all i hi
    have hfin_target : volume (attracting ∩ ball c (6 * r)) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
    have hfin_i : ∀ i : Fin m,
        volume (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) ≠ ⊤ :=
      fun _ => measure_ball_lt_top.ne
    have henn : ∑ i : Fin m,
        volume (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) ≤
          volume (attracting ∩ ball c (6 * r)) := by
      rw [← measure_biUnion_finset (fun i _ j _ hij => hpair hij) (fun i _ => hB_meas i)]
      exact measure_mono hU_sub
    have hreal := ENNReal.toReal_mono hfin_target henn
    rw [ENNReal.toReal_sum (fun i _ => hfin_i i)] at hreal
    simpa [measureReal_def] using hreal
  have hl2 : ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤
      576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) := by
    have hvol_each : ∀ i : Fin m,
        volume.real (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) =
          (π / 16) * ((jac (V i.castSucc))⁻¹) ^ 2 := by
      intro i
      have hjac : 0 < jac (V i.castSucc) := jac_pos (V i.castSucc)
      have hrad_nn : 0 ≤ 1 / (4 * jac (V i.castSucc)) := by positivity
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hrad_nn, ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp [hjac.ne']
      ring
    have hsum_eq : ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 =
        (16 / (π * r ^ 2)) *
          ∑ i : Fin m, volume.real (ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc)))) := by
      simp_rw [hvol_each, ← Finset.mul_sum, div_pow, ← Finset.sum_div]
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hr.ne', hpi]
    rw [hsum_eq]
    have hfac_eq : 576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) =
        (16 / (π * r ^ 2)) * volume.real (attracting ∩ ball c (6 * r)) := by
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hr.ne', hpi]
      ring
    rw [hfac_eq]
    exact mul_le_mul_of_nonneg_left hvol_sum_le (by positivity)
  have hterm : ∀ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤
      576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) := by
    intro i
    have hle : ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤
        ∑ j : Fin m, ((jac (V j.castSucc))⁻¹ / r) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => ((jac (V j.castSucc))⁻¹ / r) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact hle.trans hl2
  refine ⟨hsub_all, hpair, hl2, hterm, ?_⟩
  intro C₀ hC₀ hm1 hsum_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hcs := sq_sum_le_card_mul_sum_sq_fin' (fun i : Fin m => (jac (V i.castSucc))⁻¹ / r)
  have hsum_div : 1 / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ / r := by
    rw [← Finset.sum_div, le_div_iff₀ hr]
    have h1 : 1 / (2 * C₀) * r = r / (2 * C₀) := by ring
    linarith
  have hsq_lo : (1 / (2 * C₀)) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hsum_div 2).trans hcs
  have hmul : (m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 ≤
      (m : ℝ) * (576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))) :=
    mul_le_mul_of_nonneg_left hl2 hm_pos.le
  have hcomb : (1 / (2 * C₀)) ^ 2 ≤
      (m : ℝ) * (576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))) :=
    hsq_lo.trans hmul
  rw [div_le_iff₀ (by positivity : 0 < 2304 * C₀ ^ 2 * (m : ℝ))]
  have h4 : (1 : ℝ) = (4 * C₀ ^ 2) * (1 / (2 * C₀)) ^ 2 := by
    field_simp [(by linarith : C₀ ≠ 0)]
    ring
  have h5 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 4 * C₀ ^ 2)
  linarith

/-- Original Theorem 3 (Unconditional Measure-Zero Elimination of `BoundedLengthDyadicChain`
and `PositiveL2KoebeChain`):
- `BoundedLengthDyadicChain c → PositiveL2KoebeChain c`,
- `ZeroAttractingDensity c → ¬PositiveL2KoebeChain c`,
- `volume {c | Renorm.InfiniteReturns c ∧ PositiveL2KoebeChain c} = 0`,
- `volume {c | Renorm.InfiniteReturns c ∧ BoundedLengthDyadicChain c} = 0`. -/
public theorem boundedLength_and_positiveL2_dyadicKoebeChain_null :
    (∀ {c : ℂ}, BoundedLengthDyadicChain c → PositiveL2KoebeChain c) ∧
    (∀ {c : ℂ}, ZeroAttractingDensity c → ¬PositiveL2KoebeChain c) ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveL2KoebeChain c} = 0 ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ BoundedLengthDyadicChain c} = 0 := by
  have hbd_imp : ∀ {c : ℂ}, BoundedLengthDyadicChain c → PositiveL2KoebeChain c := by
    rintro c ⟨C₀, M, hC₀, hM1, hchain⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM1)
    refine ⟨1 / (4 * C₀ ^ 2 * (M : ℝ)), by positivity, fun δ hδ => ?_⟩
    obtain ⟨r, m, V, hr, hrδ, hm1, hmM, hin, hper, hsep, hsum⟩ := hchain δ hδ
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
    have hcs := sq_sum_le_card_mul_sum_sq_fin' (fun i : Fin m => (jac (V i.castSucc))⁻¹ / r)
    have hsum_div : 1 / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ / r := by
      rw [← Finset.sum_div, le_div_iff₀ hr]
      have h1 : 1 / (2 * C₀) * r = r / (2 * C₀) := by ring
      linarith
    have hsq_lo : (1 / (2 * C₀)) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hsum_div 2).trans hcs
    have hM_lo : (1 / (2 * C₀)) ^ 2 ≤ (M : ℝ) * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 :=
      hsq_lo.trans (mul_le_mul_of_nonneg_right hm_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine ⟨r, m, V, hr, hrδ, hm1, hin, hper, hsep, ?_⟩
    rw [div_le_iff₀ (by positivity : 0 < 4 * C₀ ^ 2 * (M : ℝ))]
    have h4 : (1 : ℝ) = (4 * C₀ ^ 2) * (1 / (2 * C₀)) ^ 2 := by
      field_simp [(by linarith : C₀ ≠ 0)]
      ring
    have h5 := mul_le_mul_of_nonneg_left hM_lo (by positivity : 0 ≤ 4 * C₀ ^ 2)
    linarith
  have hzero_neg : ∀ {c : ℂ}, ZeroAttractingDensity c → ¬PositiveL2KoebeChain c := by
    intro c hzd ⟨η, hη, hpos⟩
    have h6 : Tendsto (fun r : ℝ => 576 * (volume.real (attracting ∩ ball c (6 * r)) /
        (π * (6 * r) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have hmul6 : Tendsto (fun r : ℝ => 6 * r) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun r : ℝ => (6 : ℝ) * r) (𝓝[>] 0) (𝓝 ((6 : ℝ) * 0)) :=
            tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          rwa [mul_zero] at h0
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos (by norm_num) hr
      simpa using (hzd.comp hmul6).const_mul 576
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) < η :=
      h6.eventually (gt_mem_nhds hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    obtain ⟨r, m, V, hr, hrδ, _hm1, hin, hper, hsep, hl2_lo⟩ := hpos δ hδ
    have hr_dist : dist r (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact hrδ
    have hlt := hδ_lt hr_dist hr
    have hbd := (dyadic_koebe_chain_l2_and_length_density_bound hr V hin hper hsep).2.2.1
    linarith
  have hpos_null : volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveL2KoebeChain c} = 0 := by
    refine measure_mono_null (fun c hc => ?_) ae_zero_attracting_density_of_exceptional.2
    exact ⟨hc.1, fun hzd => hzero_neg hzd hc.2⟩
  have hbd_null : volume {c : ℂ | Renorm.InfiniteReturns c ∧ BoundedLengthDyadicChain c} = 0 := by
    refine measure_mono_null (fun c hc => ?_) hpos_null
    exact ⟨hc.1, hbd_imp hc.2⟩
  exact ⟨hbd_imp, hzero_neg, hpos_null, hbd_null⟩

private lemma window_separation {U W : ↑components} {R : ℝ}
    (hw : Punctures.Shape.Window U R) (hper : period W ≤ period U) (hne : W ≠ U) :
    8 * R ≤ dist (central W).val (central U).val := by
  by_contra hlt
  push Not at hlt
  have hW_in : (central W).val ∈ ball (central U).val (8 * R) := Metric.mem_ball.mpr hlt
  rcases lt_or_eq_of_le hper with hltp | heqp
  · have hcl0 : clear (central U).val (8 * R) (period U - 1 - 0) := by
      simpa [Nat.sub_zero] using hw.free
    have hge := Ramified.smaller_dist_offset hcl0 (by omega : period W + 0 < period U)
    exact (Metric.mem_ball.mp hW_in).not_ge hge
  · have hcritW : critical (period U - 1) (central W).val = 0 := by
      rw [← heqp]
      exact (central_hit W).hit
    have hEq := hw.only (central W).val hW_in hcritW
    have hsep := (distinct_components_center_separation hne).1
    rw [hEq, dist_self] at hsep
    have h1 : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith [jac_pos U])
    have h2 : 0 < 1 / (4 * jac W) := div_pos one_pos (by linarith [jac_pos W])
    linarith

/-- Original Theorem 4 (Front A — Pointwise Unconditional Window-Radius Collapse on `HasFixedScalePeer c`):
On EVERY `HasFixedScalePeer c` (both on `remainingBoundary` and on `Periods.hidden`),
there exist witnessing sequences `U, D : ℕ → ↑components` and `r : ℕ → ℝ` such that:
- `Tendsto (fun k => jac (U k)) atTop atTop`, and
- `Tendsto r atTop (𝓝 0)`. -/
public theorem hasFixedScalePeer_window_radius_tendsto_zero
    {c : ℂ} (hpeer : HasFixedScalePeer c) :
    ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
      Tendsto (fun k => jac (U k)) atTop atTop ∧
      Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ k in atTop,
        period (D k) = 2 * period (U k) ∧
        1 / 4 ≤ dist (central (D k)).val (central (U k)).val * jac (U k) ∧
        dist (central (D k)).val (central (U k)).val * jac (U k) < Double.cost + 1) := by
  obtain ⟨U, D, r, hwin, hrjac, harea, hscore, hvol_dist, _hatom, _hrtot, hD_pack, hdist⟩ := hpeer
  have hdist_ne0 : ∀ᶠ k in atTop, dist c (central (U k)).val ≠ 0 := by
    filter_upwards [hscore.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 3 * π / 2))] with k hk
    intro h0
    rw [h0, sq, mul_zero, div_zero] at hk
    exact lt_irrefl 0 hk
  have hvol_zero : Tendsto (fun k => volume.real (U k).val) atTop (𝓝 0) := by
    have hdist2 : Tendsto (fun k => dist c (central (U k)).val ^ 2) atTop
        (𝓝 (Metric.infDist c Mᶜ ^ 2)) := hdist.pow 2
    have hprod : Tendsto (fun k => (volume.real (U k).val / dist c (central (U k)).val ^ 2) *
        dist c (central (U k)).val ^ 2) atTop (𝓝 (0 * Metric.infDist c Mᶜ ^ 2)) :=
      hvol_dist.mul hdist2
    rw [zero_mul] at hprod
    refine hprod.congr' (hdist_ne0.mono fun k hk => ?_)
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hk)
  have hjac_atTop : Tendsto (fun k => jac (U k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let B' : ℝ := max B 1
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hpi : 0 < π := Real.pi_pos
    have h1 : ∀ᶠ k in atTop, π < jac (U k) ^ 2 * volume.real (U k).val :=
      harea.eventually (lt_mem_nhds (by linarith : π < 3 * π / 2))
    have h2 : ∀ᶠ k in atTop, volume.real (U k).val < π / B' ^ 2 :=
      hvol_zero.eventually (gt_mem_nhds (by positivity : 0 < π / B' ^ 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨ha, hv⟩ := hN k hk
    have hjac_pos : 0 < jac (U k) := jac_pos (U k)
    have hsq : B' ^ 2 < jac (U k) ^ 2 := by
      have hmul : jac (U k) ^ 2 * volume.real (U k).val < jac (U k) ^ 2 * (π / B' ^ 2) :=
        mul_lt_mul_of_pos_left hv (pow_pos hjac_pos 2)
      have hpi_lt : π < jac (U k) ^ 2 * (π / B' ^ 2) := ha.trans hmul
      have hrew : jac (U k) ^ 2 * (π / B' ^ 2) = (jac (U k) ^ 2 / B' ^ 2) * π := by ring
      rw [hrew] at hpi_lt
      have h1lt : 1 < jac (U k) ^ 2 / B' ^ 2 := by
        exact lt_of_mul_lt_mul_right (by linarith : 1 * π < (jac (U k) ^ 2 / B' ^ 2) * π) hpi.le
      rwa [one_lt_div (pow_pos hB'_pos 2)] at h1lt
    have hB'_le : B' ≤ jac (U k) := by nlinarith
    exact (le_max_left B 1).trans hB'_le
  have hr_pos : ∀ᶠ k in atTop, 0 < r k := by
    filter_upwards [hrjac.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact pos_of_mul_pos_left hk (jac_pos (U k)).le
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hfreq_ge : ∃ᶠ k in atTop, ε ≤ r k := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp hr_pos
      obtain ⟨k, hk, hge⟩ := hnot (max N N0)
      refine ⟨k, (le_max_left N N0).trans hk, ?_⟩
      have hpos_k : 0 < r k := hN0 k ((le_max_right N N0).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos_k] at hge
      exact hge
    have hfreq_good : ∃ᶠ k in atTop, ε ≤ r k ∧ Punctures.Shape.Window (U k) (r k) :=
      hfreq_ge.and_eventually hwin
    have hex_next : ∀ (n : ℕ) (M : ℝ), ∃ k > n,
        ε ≤ r k ∧ Punctures.Shape.Window (U k) (r k) ∧ M < jac (U k) := by
      intro n M
      have hev_jac : ∀ᶠ k in atTop, M < jac (U k) := hjac_atTop.eventually (eventually_gt_atTop M)
      have hev_gt : ∀ᶠ k in atTop, n < k := eventually_gt_atTop n
      obtain ⟨k, ⟨⟨hrk, hwk⟩, hjk⟩, hkn⟩ := ((hfreq_good.and_eventually hev_jac).and_eventually hev_gt).exists
      exact ⟨k, hkn, hrk, hwk, hjk⟩
    choose next hnext_gt hnext_r hnext_w hnext_j using hex_next
    let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun _ prev => next prev (jac (U prev)))
    have hφ_r : ∀ n, ε ≤ r (φ n) := by
      intro n
      cases n with
      | zero => exact hnext_r 0 0
      | succ n => exact hnext_r (φ n) (jac (U (φ n)))
    have hφ_w : ∀ n, Punctures.Shape.Window (U (φ n)) (r (φ n)) := by
      intro n
      cases n with
      | zero => exact hnext_w 0 0
      | succ n => exact hnext_w (φ n) (jac (U (φ n)))
    have hφ_j : StrictMono (fun n => jac (U (φ n))) :=
      strictMono_nat_of_lt_succ fun n => hnext_j (φ n) (jac (U (φ n)))
    have hφ_mem : ∀ n, (central (U (φ n))).val ∈ closedBall (0 : ℂ) 2 := by
      intro n
      have hM : (central (U (φ n))).val ∈ M :=
        component_sub (U (φ n)) ((center_estimate (U (φ n))).1 (Metric.mem_ball_self
          (div_pos one_pos (by linarith [jac_pos (U (φ n))]))))
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [critical] using critical_bound hM 0
    obtain ⟨z₀, _hz₀, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hφ_mem
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim (4 * ε) (by positivity)
    have hdist_lt : dist (central (U (φ (ψ N)))).val (central (U (φ (ψ (N + 1))))).val < 8 * ε := by
      have h1 : dist (central (U (φ (ψ N)))).val z₀ < 4 * ε := hN N le_rfl
      have h2 : dist (central (U (φ (ψ (N + 1))))).val z₀ < 4 * ε := hN (N + 1) (Nat.le_succ N)
      have htri := dist_triangle (central (U (φ (ψ N)))).val z₀ (central (U (φ (ψ (N + 1))))).val
      rw [dist_comm z₀ _] at htri
      linarith
    have hne : U (φ (ψ N)) ≠ U (φ (ψ (N + 1))) := by
      intro heq
      have hlt : jac (U (φ (ψ N))) < jac (U (φ (ψ (N + 1)))) :=
        hφ_j (hψ_mono (Nat.lt_succ_self N))
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    rcases le_total (period (U (φ (ψ N)))) (period (U (φ (ψ (N + 1))))) with hle | hge
    · have hsep := window_separation (hφ_w (ψ (N + 1))) hle hne
      have hrge := hφ_r (ψ (N + 1))
      linarith
    · have hsep := window_separation (hφ_w (ψ N)) hge hne.symm
      have hrge := hφ_r (ψ N)
      rw [dist_comm] at hsep
      linarith
  exact ⟨U, D, r, hwin, hrjac, hjac_atTop, hr_zero,
    hD_pack.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- Original Theorem 5 (Upgraded Exact 4-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Unconditionally sharpens Pass 130's 4-cell decomposition by eliminating `¬ZeroAttractingDensity`,
`BoundedLengthDyadicChain`, and `PositiveL2KoebeChain`, upgrading the `remainingBoundary`
cascade cell from `DyadicKoebeChain` to `VanishingL2DyadicKoebeChain`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fourfold_vanishingL2_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧ VanishingL2DyadicKoebeChain c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0 := by
  rw [persistentPairs_dyadic_koebe_chain_dichotomy.2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    refine measure_mono_null (fun c hc => ?_) h2
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    have hzd_null := ae_zero_attracting_density_of_exceptional.2
    refine measure_mono_null (fun c hc => ?_) (measure_union_null hzd_null h2)
    by_cases hzd : ZeroAttractingDensity c
    · exact Or.inr ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
        ⟨hc.2.2.2.2, hzd, boundedLength_and_positiveL2_dyadicKoebeChain_null.2.1 hzd⟩⟩
    · exact Or.inl ⟨hc.1, hzd⟩

end

end MandelbrotArea.QuadTransferKoebeDensityNullBridge
