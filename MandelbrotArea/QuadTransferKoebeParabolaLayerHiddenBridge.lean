module

public import MandelbrotArea.QuadTransferKoebeBlocksCascadeDoublingBridge
public import MandelbrotArea.SurgeryParabolaCoverage
public import MandelbrotArea.SurgeryParabolaNearest
public import MandelbrotArea.SurgeryParabolaAlternative
public import MandelbrotArea.SurgeryLayerObstruction
public import MandelbrotArea.SurgeryLayerContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 151: No-`Low` Superlinear `Surgery.Parabola.obstruction` Score Blowup, `Periods.hidden`
# Unconditional `Surgery.Parabola.Step` Boundary Descent & `reach` Gap Ceiling, and Automatic
# `Surgery.Layer.size` Blowup Across All 5 Cells

This bridge establishes four original locks across the 5 remaining open cells of
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **No-`Low` Superlinear Score Blowup & Inward Hyperbolic Disk Geometry (All 5 Cells):**
   Combines `Surgery.Parabola.obstruction`, `Surgery.Parabola.disk`, and `Surgery.Parabola.nearest_area`
   (none of which require `Visits.Low`!): on every `c ∈ exceptional` with `¬Ample c`, for every `B > 0`,
   eventually for all `n` and every `Cluster.Nearest c n H`, `B * (n / period H) < dist c (central H) * jac H`,
   while `H.val` contains an explicit inward hyperbolic disk `ball x (127 * reach n H / 128)` at distance
   `dist c x = dist c (central H) - reach n H` and area `(times n H * Edge.radius H)^2 * π ≤ 2*10^40 * area H`.

2. **`Periods.hidden` Unconditional `Surgery.Parabola.Step` Descent & Exact `reach` Gap Ceiling
   (Cells 4 & 5, No `Visits.Low` & No `¬Ample`):**
   For every `c ∈ Periods.hidden` with `ball c R₀ ⊆ Periods.hidden`, `ball c R₀` is disjoint from every
   hyperbolic component `H.val`. By convexity of `ℂ`, any disk `ball x (127 * T / 128) ⊆ H.val` with
   `dist c x = dist c (central H) - T` must satisfy `R₀ + 127 * T / 128 ≤ dist c (central H) - T`, i.e.,
   `(255 / 128) * T ≤ dist c (central H) - R₀`. Consequently:
   - For EVERY `H` and EVERY `T > (128 / 255) * (dist c (central H) - R₀)` (in particular `T = dist c (central H) - R₀`),
     the inward-disk branch of `Surgery.Parabola.alternative` is impossible, unconditionally forcing a
     strictly closer step component `G` with `Surgery.Parabola.Step c H G T`;
   - For EVERY `Cluster.Nearest c n H`, `(255 / 128) * Surgery.Parabola.reach n H ≤ dist c (central H) - R₀`,
     hence `((n / period H : ℕ) : ℝ) / (4 * 10^20 * jac H) ≤ (128 / 255) * (dist c (central H) - R₀)`.

3. **Automatic `Surgery.Layer.size` Blowup & `Packet` Failure (All 5 Cells):**
   Substitutes the explicit admissible radius
   `R(c, C, n, H) = max (10^36 * dist c (central H)) (10^18 * dist c (central H) * log (((n:ℝ)+1)^3 * C))`
   into `Surgery.Layer.automatic` + `Surgery.Layer.obstruction` to obtain an unconditional
   `A * Layer.ballMass n H (dist c (central H)) A < Layer.size c n R` blowup at every `Visits.Low c C n`
   scale, paired with `Surgery.Layer.failure` for every `Layer.Packet`.

4. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_blocks_cascade_doubling_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_parabola_layer_hidden_cells`.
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

namespace MandelbrotArea.QuadTransferKoebeParabolaLayerHiddenBridge
noncomputable section

/-- Helper: two disjoint open balls in `ℂ` of positive radii have center distance at least the sum
of their radii. -/
public lemma disjoint_balls_radii_le_dist {c x : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (ball c r₁) (ball x r₂)) : r₁ + r₂ ≤ dist c x := by
  by_contra hlt
  push Not at hlt
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let t : ℝ := r₁ / (r₁ + r₂)
  let z : ℂ := c + (t : ℂ) * (x - c)
  have hz1 : z ∈ ball c r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - c = (t : ℂ) * (x - c) := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t),
      ← dist_eq_norm, dist_comm]
    have : t * dist c x < t * (r₁ + r₂) :=
      mul_lt_mul_of_pos_left hlt (div_pos hr₁ hsum)
    have ht : t * (r₁ + r₂) = r₁ := div_mul_cancel₀ r₁ hsum.ne'
    linarith
  have hz2 : z ∈ ball x r₂ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - x = (((1 - t : ℝ) : ℂ)) * (c - x) := by
      push_cast
      ring
    have h1t : 1 - t = r₂ / (r₁ + r₂) := by
      dsimp [t]
      field_simp
      ring
    rw [hsub, norm_mul, Complex.norm_real, h1t, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm]
    have : (r₂ / (r₁ + r₂)) * dist c x < (r₂ / (r₁ + r₂)) * (r₁ + r₂) :=
      mul_lt_mul_of_pos_left hlt (div_pos hr₂ hsum)
    have ht : (r₂ / (r₁ + r₂)) * (r₁ + r₂) = r₂ := div_mul_cancel₀ r₂ hsum.ne'
    linarith
  exact Set.disjoint_left.mp hdisj hz1 hz2

/-- Original Theorem 1 (All 5 Cells, No-`Low` Superlinear `Surgery.Parabola.obstruction` Score Blowup
& Inward Hyperbolic Disk Geometry). -/
public theorem not_ample_parabola_superlinear_score_and_inward_disk_geometry
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c) :
    (∀ {B : ℝ}, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      B * ((n / period H : ℕ) : ℝ) < dist c (central H).val * jac H) ∧
    (∀ (n : ℕ) (H : ↑components), Cluster.Nearest c n H →
      (∃ x : ℂ, dist x (central H).val = Surgery.Parabola.reach n H ∧
        dist c x = dist c (central H).val - Surgery.Parabola.reach n H ∧
        ball x (127 * Surgery.Parabola.reach n H / 128) ⊆ H.val) ∧
      (Surgery.Crowd.times n H * Surgery.Edge.radius H) ^ 2 * π ≤
        2 * 10 ^ 40 * volume.real H.val) := by
  refine ⟨fun {B} hB => ?_, fun n H hnear => ⟨Surgery.Parabola.disk hc.2 hnear,
    Surgery.Parabola.nearest_area hc.2 hnear⟩⟩
  filter_upwards [Surgery.Parabola.obstruction hc.2 hB hnotA] with n hn H hnear
  exact hn H hnear

/-- Original Theorem 2 (`Periods.hidden` Unconditional `Surgery.Parabola.Step` Boundary Descent &
Exact `reach` Gap Ceiling — Cells 4 & 5, No `Visits.Low` & No `¬Ample`). -/
public theorem hidden_parabola_boundary_step_and_reach_gap_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ H : ↑components, R₀ < dist c (central H).val) ∧
      (∀ (H : ↑components) (T : ℝ),
        (128 / 255 : ℝ) * (dist c (central H).val - R₀) < T →
          ∃ G : ↑components, Surgery.Parabola.Step c H G T) ∧
      (∀ (n : ℕ) (H : ↑components), Cluster.Nearest c n H →
        (255 / 128 : ℝ) * Surgery.Parabola.reach n H ≤ dist c (central H).val - R₀ ∧
        ((n / period H : ℕ) : ℝ) / (4 * 10 ^ 20 * jac H) ≤
          (128 / 255 : ℝ) * (dist c (central H).val - R₀)) := by
  have hcexc : c ∈ exceptional := by
    rw [Periods.hidden_eq] at hh
    exact interior_subset hh
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp Periods.hidden_open c hh
  have hdisjH : ∀ H : ↑components, Disjoint (ball c R₀) H.val := by
    intro H
    rw [Set.disjoint_left]
    intro z hz hH
    have hmem : z ∈ Periods.hidden := hball hz
    rw [Periods.hidden_eq] at hmem
    exact outside_component (interior_subset hmem).2 H hH
  have hstrict : ∀ H : ↑components, R₀ < dist c (central H).val := by
    intro H
    have hopen : IsOpen H.val := component_open H.2
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.mp hopen (central H).val (Dirichlet.center_in H)
    have hdisj : Disjoint (ball c R₀) (ball (central H).val ρ) :=
      (hdisjH H).mono_right hρball
    have hle := disjoint_balls_radii_le_dist hR₀ hρ hdisj
    linarith
  have hstep : ∀ (H : ↑components) (T : ℝ),
      (128 / 255 : ℝ) * (dist c (central H).val - R₀) < T →
        ∃ G : ↑components, Surgery.Parabola.Step c H G T := by
    intro H T hT
    have hgap : 0 < dist c (central H).val - R₀ := sub_pos.mpr (hstrict H)
    have hTpos : 0 < T := lt_trans (by positivity) hT
    rcases Surgery.Parabola.alternative hcexc.2 H hTpos with ⟨x, _, hcx, hsub⟩ | hG
    · exfalso
      have hdisj : Disjoint (ball c R₀) (ball x (127 * T / 128)) :=
        (hdisjH H).mono_right hsub
      have hle := disjoint_balls_radii_le_dist hR₀ (by positivity : 0 < 127 * T / 128) hdisj
      linarith
    · exact hG
  refine ⟨R₀, hR₀, hstrict, hstep, fun n H hnear => ?_⟩
  obtain ⟨x, _, hcx, hsub⟩ := Surgery.Parabola.disk hcexc.2 hnear
  have hrpos : 0 < Surgery.Parabola.reach n H := (Surgery.Parabola.chosen hnear.1).1
  have hdisj : Disjoint (ball c R₀) (ball x (127 * Surgery.Parabola.reach n H / 128)) :=
    (hdisjH H).mono_right hsub
  have hle := disjoint_balls_radii_le_dist hR₀ (by positivity) hdisj
  have hreach_le : (255 / 128 : ℝ) * Surgery.Parabola.reach n H ≤ dist c (central H).val - R₀ := by
    linarith
  refine ⟨hreach_le, ?_⟩
  have hjac : 0 < jac H := jac_pos H
  have hsc : (1 / 4 : ℝ) ≤ Surgery.Edge.radius H * jac H := (Surgery.Edge.scales H).1
  have hrad_ge : 1 / (4 * jac H) ≤ Surgery.Edge.radius H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have htimes_nonneg : (0 : ℝ) ≤ ((n / period H : ℕ) : ℝ) := Nat.cast_nonneg _
  have hreach_ge : ((n / period H : ℕ) : ℝ) / (4 * 10 ^ 20 * jac H) ≤
      Surgery.Parabola.reach n H := by
    unfold Surgery.Parabola.reach Surgery.Crowd.times
    have hmul : ((n / period H : ℕ) : ℝ) * (1 / (4 * jac H)) ≤
        ((n / period H : ℕ) : ℝ) * Surgery.Edge.radius H :=
      mul_le_mul_of_nonneg_left hrad_ge htimes_nonneg
    have hdiv : ((n / period H : ℕ) : ℝ) * (1 / (4 * jac H)) / 10 ^ 20 =
        ((n / period H : ℕ) : ℝ) / (4 * 10 ^ 20 * jac H) := by
      field_simp
    linarith [div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 10 ^ 20)]
  linarith

/-- Original Theorem 3 (All 5 Cells — Automatic `Surgery.Layer.size` Blowup & `Packet` Failure). -/
public theorem not_ample_automatic_layer_size_blowup_and_packet_failure
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c)
    {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
    (∀ᶠ n : ℕ in atTop, Visits.Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      let R := max (10 ^ 36 * dist c (central H).val)
        (10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C))
      Surgery.Layer.Wide c C n (dist c (central H).val) R ∧
      A * Surgery.Layer.ballMass n H (dist c (central H).val) A < Surgery.Layer.size c n R) ∧
    (∀ {M : ℝ}, 0 ≤ M → ∃ δ : ℝ, 0 < δ ∧ ∀ n, Visits.Low c C n →
      ∀ H : ↑components, period H ≤ n → dist c (central H).val ≤ δ →
      ∀ R, dist c (central H).val ≤ R →
      ∀ J, Surgery.Layer.Packet c H (Surgery.Layer.disk c n R) J M →
        M * Surgery.Layer.mass n J < Surgery.Layer.remainder c C n R H J) := by
  refine ⟨?_, fun {M} hM => Surgery.Layer.failure hc.2 hC hnotA hM⟩
  filter_upwards [Surgery.Layer.obstruction hc.2 hC hnotA hA] with n hn hlow H hnear
  set R := max (10 ^ 36 * dist c (central H).val)
    (10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C))
  have hR1 : 10 ^ 36 * dist c (central H).val ≤ R := le_max_left _ _
  have hR2 : 10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C) ≤ R :=
    le_max_right _ _
  have hRpos : 0 ≤ R := le_trans (by positivity [center_dist_pos hc.2 H]) hR1
  have htimes : 1 ≤ Surgery.Crowd.times n H := Surgery.Crowd.times_one hnear.1
  have hRtimes : 10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C) ≤
      R * Surgery.Crowd.times n H :=
    hR2.trans (le_mul_of_one_le_right hRpos htimes)
  have hwide : Surgery.Layer.Wide c C n (dist c (central H).val) R :=
    Surgery.Layer.automatic hc.2 hnear hR1 hRtimes
  exact ⟨hwide, hn hlow H hnear R hwide⟩

/-- Original Theorem 4 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_parabola_layer_hidden_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ {B : ℝ}, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
          B * ((n / period H : ℕ) : ℝ) < dist c (central H).val * jac H) ∧
        (∀ {C A : ℝ}, 1 ≤ C → 0 ≤ A → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            A * Surgery.Layer.ballMass n H (dist c (central H).val) A <
              Surgery.Layer.size c n (max (10 ^ 36 * dist c (central H).val)
                (10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C))))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∀ {B : ℝ}, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
          B * ((n / period H : ℕ) : ℝ) < dist c (central H).val * jac H) ∧
        (∀ {C A : ℝ}, 1 ≤ C → 0 ≤ A → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            A * Surgery.Layer.ballMass n H (dist c (central H).val) A <
              Surgery.Layer.size c n (max (10 ^ 36 * dist c (central H).val)
                (10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C))))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∀ {B : ℝ}, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
          B * ((n / period H : ℕ) : ℝ) < dist c (central H).val * jac H) ∧
        (∀ {C A : ℝ}, 1 ≤ C → 0 ≤ A → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Cluster.Nearest c n H →
            A * Surgery.Layer.ballMass n H (dist c (central H).val) A <
              Surgery.Layer.size c n (max (10 ^ 36 * dist c (central H).val)
                (10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C))))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {B : ℝ}, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
          B * ((n / period H : ℕ) : ℝ) < dist c (central H).val * jac H) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          (∀ (H : ↑components) (T : ℝ), (128 / 255 : ℝ) * (dist c (central H).val - R₀) < T →
            ∃ G : ↑components, Surgery.Parabola.Step c H G T) ∧
          (∀ (n : ℕ) (H : ↑components), Cluster.Nearest c n H →
            (255 / 128 : ℝ) * Surgery.Parabola.reach n H ≤ dist c (central H).val - R₀))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {B : ℝ}, 0 < B → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
          B * ((n / period H : ℕ) : ℝ) < dist c (central H).val * jac H) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          (∀ (H : ↑components) (T : ℝ), (128 / 255 : ℝ) * (dist c (central H).val - R₀) < T →
            ∃ G : ↑components, Surgery.Parabola.Step c H G T) ∧
          (∀ (n : ℕ) (H : ↑components), Cluster.Nearest c n H →
            (255 / 128 : ℝ) * Surgery.Parabola.reach n H ≤ dist c (central H).val - R₀))} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_blocks_cascade_doubling_cells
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
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, _, _, _, _⟩
      refine ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA,
        (not_ample_parabola_superlinear_score_and_inward_disk_geometry hinf.exceptional_mem hnotA).1,
        fun hC hA => ?_⟩
      filter_upwards [(not_ample_automatic_layer_size_blowup_and_packet_failure
        hinf.exceptional_mem hnotA hC hA).1] with n hn hlow H hnear
      exact (hn hlow H hnear).2
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _⟩
      refine ⟨hinf, hrem, hpeer, hmic, hzd, hnotA,
        (not_ample_parabola_superlinear_score_and_inward_disk_geometry hinf.exceptional_mem hnotA).1,
        fun hC hA => ?_⟩
      filter_upwards [(not_ample_automatic_layer_size_blowup_and_packet_failure
        hinf.exceptional_mem hnotA hC hA).1] with n hn hlow H hnear
      exact (hn hlow H hnear).2
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA, _⟩
      refine ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA,
        (not_ample_parabola_superlinear_score_and_inward_disk_geometry hinf.exceptional_mem hnotA).1,
        fun hC hA => ?_⟩
      filter_upwards [(not_ample_automatic_layer_size_blowup_and_packet_failure
        hinf.exceptional_mem hnotA hC hA).1] with n hn hlow H hnear
      exact (hn hlow H hnear).2
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, _, _⟩
      obtain ⟨R₀, hR₀, hst, hstep, hreach⟩ := hidden_parabola_boundary_step_and_reach_gap_lock hh
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne,
        (not_ample_parabola_superlinear_score_and_inward_disk_geometry hinf.exceptional_mem hnotA).1,
        ⟨R₀, hR₀, hst, hstep, fun n H hnear => (hreach n H hnear).1⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, _, _⟩
      obtain ⟨R₀, hR₀, hst, hstep, hreach⟩ := hidden_parabola_boundary_step_and_reach_gap_lock hh
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne,
        (not_ample_parabola_superlinear_score_and_inward_disk_geometry hinf.exceptional_mem hnotA).1,
        ⟨R₀, hR₀, hst, hstep, fun n H hnear => (hreach n H hnear).1⟩⟩

end
end MandelbrotArea.QuadTransferKoebeParabolaLayerHiddenBridge
