module

public import MandelbrotArea.QuadTransferBranchesArcBridge
public import MandelbrotArea.RimReturnGapPowerArcGain
public import MandelbrotArea.RimReturnGapPowerArcPaths
public import MandelbrotArea.RimReturnGapPacketCount
public import MandelbrotArea.RimReturnGapPowerRank
public import MandelbrotArea.RimReturnGapSweepSparse
public import MandelbrotArea.RimReturnGapExtendBase
public import MandelbrotArea.LocalCubicTargetAlternative
public import MandelbrotArea.LocalCubicAbundance
public import MandelbrotArea.LocalCubicRateCoverage
public import MandelbrotArea.RescaleCircuitWindow
public import MandelbrotArea.RescaleMotionRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arc Gain, Sweep Sparsity, Packet Counting, Circuit Windows, and Motion Rigidity Bridges

This module bridges the remaining prebuilt `Power.Arc`, `Sweep.Sparse`, `Packet.Count`,
`Power.Record`, `LocalCubic`, `RescaleCircuitWindow`, and `RescaleMotionRigidity` leaves
into the `QuadTransfer` Branch (a)/(b) dichotomy and planar zero-area framework:

1. **`Shielded`-scale `Sweep.sparse`, `Packet.count`, and `Power.Record.gap` via `Extension.base`**:
   - Transfers `RimReturnGapSweepSparse.sparse` to every `Shielded c k B` scale: any 1-Lipschitz
     test function `f : ℂ → ℝ` admits a clean `θ`-band avoiding all earlier small-`dyn` visits
     in the `T * α * ‖critical k c‖`-ball.
   - Transfers `RimReturnGapPacketCount.count` to every `Shielded c k B` scale: any finite set
     of forward-controlled visits `i ≤ k + 1` in the `T * (α * ‖critical k c‖)^2`-ball around `c`
     has uniform `(k, m)`-independent cardinality cap `I.card ≤ M`.
   - Fuses `Extension.base`, `RimReturnGapPacketCount.count` (automatically discharging
     `Record.PacketBound`), `Record.controlled`, and `Record.gap` at `Shielded c k B` scales.

2. **Upgraded `logarithmic_samples` dichotomy with `Paths`, `Initial ∨ Cross`, and `Initial ∨ Repeat`,
   plus `LocalCubic.gains` + `ContactsAtScale.Single` at proximity-drop scales**:
   - Upgrades Pass 21's `logarithmic_samples_two_way_dichotomy_of_not_ample`: on Branch (b)
     (`‖dyn c (n + 1)‖ ≤ θ`), `Paths c n q₀ T_p δ_p` holds UNCONDITIONALLY alongside the full
     `Branches.Local` + cascading `Spans` + `Weight.energy` cascade; on Branch (a)
     (`θ < ‖dyn c (n + 1)‖ ≤ A`), any fixed contact gain `ε_g ≤ Contacts.gain c n` forces
     `Paths`, `LocalCubic.Target.Initial ∨ Cross`, and `LocalCubic.Target.Initial ∨ Repeat`.
   - Fuses `LocalCubicAbundance.gains` with `RimReturnGapSweepSingle.single` on `Shielded`
     proximity-drop scales.

3. **`RescaleCircuitWindow` & `RescaleMotionRigidity` on `Contacts.Deep` scales, and 6 new planar
   zero-area (`volume = 0`) criteria**:
   - Fuses `RescaleCircuitWindow.multiples` with `RescalePowerWindow.multiples` and with
     `RescaleMotionRigidity.rigidity` (on `frontier M`).
   - Proves planar `volume = 0` criteria from `RimReturnGapPowerArcGain.coverage`,
     `LocalCubic.Target.alternative` + `Flat.repeat_at`, `RimReturnGapPowerArcPaths.gain_paths`,
     `RescaleCircuitWindow.multiples`, `RescaleMotionRigidity.rigidity`, and
     `LocalCubic.Rate.coverage`.
-/

open Set Filter Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Growth
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale
open Ramified.Landing.FullPull.Gap.RigidReturn
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc

/-! ### 1. `Shielded`-scale `Sweep.sparse`, `Packet.count`, and `Power.Record.gap` -/

/-- `RimReturnGapSweepSparse.sparse` transferred directly to `Shielded c k B` scales via
`Extension.base`: for every 1-Lipschitz test function `f : ℂ → ℝ` (`Test f`) and offset `τ`,
there is a band shift `i ∈ [1, 2]` whose `θ`-strip avoids every earlier small-`dyn` visit
`j ≤ k` in the `T * α * ‖critical k c‖`-ball. -/
public theorem shielded_sweep_sparse
    {B T R : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hR : 0 < R) :
    ∃ α θ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
        ∀ (f : ℂ → ℝ), RigidReturn.Sweep.Test f → ∀ τ : ℝ,
          ∃ i ∈ Icc (1 : ℝ) 2, ∀ j ≤ k,
            ‖critical j c‖ ≤ T * (α * ‖critical k c‖) →
            ‖dyn c (j + 1)‖ ≤ θ →
            θ * (α * ‖critical k c‖) < |f (critical j c) - (τ + i * R) * (α * ‖critical k c‖)| := by
  obtain ⟨α, hα0, hα1, hbase⟩ := RigidReturn.Extension.base hB
  obtain ⟨θ, hθ0, hθ1, hsp⟩ := RigidReturn.Sweep.sparse hT hR
  exact ⟨α, θ, hα0, hα1, hθ0, hθ1, fun hinf hsh f hf τ ↦
    hsp (hbase hinf.exceptional_mem.2 hsh) hinf f hf τ⟩

/-- `RimReturnGapPacketCount.count` transferred directly to `Shielded c k B` scales via
`Extension.base`: uniform `(k, m)`-independent cardinality cap `I.card ≤ M` for any finite set
of `Packet.Forward`-controlled visits `i ≤ k + 1` in the `T * (α * ‖critical k c‖)^2`-ball around `c`. -/
public theorem shielded_packet_count_bound
    {B T δ : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (α : ℝ) (M : ℕ), 0 < α ∧ α ≤ 1 ∧
      ∀ {c : ℂ} {k m : ℕ} {I : Finset ℕ}, InfiniteReturns c → Shielded c k B → 0 < m →
        (∀ i ∈ I, i ≤ k + 1 ∧
          dist (critical i c) c ≤ T * (α * ‖critical k c‖) ^ 2 ∧
          Packet.Forward c m i (δ * (α * ‖critical k c‖) ^ 2)) →
        I.card ≤ M := by
  obtain ⟨α, hα0, hα1, hbase⟩ := RigidReturn.Extension.base hB
  obtain ⟨M, hM⟩ := Packet.count hT hδ0 hδ1
  exact ⟨α, M, hα0, hα1, fun hinf hsh hm hI ↦
    hM (hbase hinf.exceptional_mem.2 hsh) hinf hm hI⟩

/-- Fuses `Extension.base`, `RimReturnGapPacketCount.count`, `Record.controlled`, and `Record.gap`
at `Shielded c k B` scales: automatically discharges `Record.PacketBound` via `Packet.count` and
produces a uniform `N : ℕ` and controlled `Near` witness `i` isolating all earlier `Carried` visits. -/
public theorem shielded_power_record_gap
    {B T ρ : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hρ0 : 0 < ρ) (h2ρ : 2 * ρ ≤ 1) :
    ∃ (α : ℝ) (N : ℕ), 0 < α ∧ α ≤ 1 ∧
      ∀ {c x : ℂ} {g : ℂ → ℂ} {k m n : ℕ} {R K C : ℝ},
        Shielded c k B →
        Power.Record c x g k m n (α * ‖critical k c‖) R K T ρ →
        0 < C → (2 * (N : ℝ) + 1) * C ≤ K →
        ∃ i : ℕ, Power.Record.Near c g m n i K (α * ‖critical k c‖) ∧
          ∀ j < i, Branches.Carried c g m j →
            dist (critical j c) (critical i c) ≤ C * ‖dyn c n‖ * (α * ‖critical k c‖) ^ 2 →
            j + m ≤ n ∧
              dist (critical j c) (critical n c) ≤ K * ‖dyn c n‖ * (α * ‖critical k c‖) ^ 2 := by
  obtain ⟨α, hα0, hα1, hbase⟩ := RigidReturn.Extension.base hB
  obtain ⟨N, hN⟩ := Packet.count (by linarith : 1 ≤ T + 2) (by positivity : 0 < 2 * ρ) h2ρ
  have hpb : Power.Record.PacketBound T ρ N := fun hBase hinf hj hI ↦ hN hBase hinf hj hI
  refine ⟨α, N, hα0, hα1, fun hsh hrec hC hCK ↦ ?_⟩
  have hBbase := hbase hrec.returns.exceptional_mem.2 hsh
  exact hrec.gap (hrec.controlled hBbase hpb) hC hCK

/-! ### 2. Upgraded `logarithmic_samples` dichotomy & `LocalCubic.gains` + `Single` -/

/-- Upgraded `RescaleRootTime.logarithmic_samples` dichotomy on `InfiniteReturns c ∧ ¬Ample c`:
produces infinitely many arbitrarily small `Shielded c n B` scales with `‖dyn c (n + 1)‖ ≤ A`
and full logarithmic proximity-flatness window where:
- **Branch (a):** `θ < ‖dyn c (n + 1)‖ ≤ A`, AND whenever `ε_g ≤ Contacts.gain c n`,
  simultaneously forces `Paths c n q₀ T_p δ_p`,
  `LocalCubic.Target.Initial c n q₀ α ∨ Cross c n (n / q₀) (α / 100000000 / 32) δ_c`, and
  `LocalCubic.Target.Initial c n q₀ ε_t ∨ LocalCubic.Target.Repeat c n q₀ ε_t`;
- **Branch (b):** `‖dyn c (n + 1)‖ ≤ θ`, AND unconditionally (with NO `Contacts.gain` floor)
  forces `Paths c n q₀ T_p δ_p` together with `Spans c n q₁ δ_sp`, `Branches.Local c n m i T η ε`,
  `Spans c m q₁ δ_sp`, and `η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem logarithmic_samples_with_paths_and_arc_dichotomy_of_not_ample
    {δ ε δ_sp ε_g α δ_c ε_t T_p δ_p : ℝ} {q₀ q₁ : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hδsp : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1)
    (hεg : 0 < ε_g) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hδc : 0 < δ_c) (hδc_le : 4 * δ_c ≤ α / 100000000 / 32)
    (hεt : 0 < ε_t) (hδp0 : 0 < δ_p) (hδp1 : δ_p ≤ 1) :
    ∃ A B T η θ : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ K r : ℝ, 0 < K → 0 < r →
        ∃ᶠ n : ℕ in atTop,
          ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A ∧ Shielded c n B ∧
          (∀ m : ℕ, 4 ^ m * ‖critical n c‖ ≤ K →
            proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)) ∧
          ((θ < ‖dyn c (n + 1)‖ ∧ ‖dyn c (n + 1)‖ ≤ A ∧
            (ε_g ≤ Contacts.gain c n →
              Paths c n q₀ T_p δ_p ∧
              (Renorm.Visits.LocalCubic.Target.Initial c n q₀ α ∨
                Cross c n (n / q₀) (α / 100000000 / 32) δ_c) ∧
              (Renorm.Visits.LocalCubic.Target.Initial c n q₀ ε_t ∨
                Renorm.Visits.LocalCubic.Target.Repeat c n q₀ ε_t))) ∨
            (‖dyn c (n + 1)‖ ≤ θ ∧ Paths c n q₀ T_p δ_p ∧ Spans c n q₁ δ_sp ∧
              ∃ m i : ℕ, q₀ * (m + 1) < n + 1 ∧
                Branches.Local c n m i T η ε ∧
                Spans c m q₁ δ_sp ∧
                η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n)) := by
  obtain ⟨A, B, T, η, θ₀, hA, hB, hT, hη, hθ₀, hlog⟩ :=
    logarithmic_samples_two_way_dichotomy_of_not_ample hδ hε hq₀ hq₁ hδsp hδsp1
  obtain ⟨η_p, hηp, hweak_p⟩ := weak_paths hq₀ hδp0 hδp1 T_p
  let θ := min θ₀ η_p
  have hθ : 0 < θ := lt_min hθ₀ hηp
  refine ⟨A, B, T, η, θ, hA, hB, hT, hη, hθ, fun {c} hinf hamp K r hK hr ↦ ?_⟩
  have hA0 : 0 < A := one_pos.trans_le hA
  have hpaths_ev := gain_paths hinf.exceptional_mem hamp hεg hA0 hq₀ hδp0 hδp1 T_p
  have harc_ev := Power.Arc.gain hinf.exceptional_mem hamp hεg hA0 hq₀ hα0 hα1 hδc hδc_le
  let B_t : ℝ := max 1 (2 / ε_t)
  have hBt : 1 ≤ B_t := le_max_left _ _
  have hBt0 : 0 < B_t := one_pos.trans_le hBt
  have hBt_eps : 1 < B_t * ε_t := by
    have h2 : 2 / ε_t ≤ B_t := le_max_right _ _
    have hmul : 2 ≤ B_t * ε_t := by
      calc (2 : ℝ) = (2 / ε_t) * ε_t := by field_simp [hεt.ne']
        _ ≤ B_t * ε_t := mul_le_mul_of_nonneg_right h2 hεt.le
    linarith
  let α_t : ℝ := min (1 / 2) (ε_t / (16384 * B_t))
  have hαt0 : 0 < α_t := by unfold α_t; positivity
  have hαt_half : α_t ≤ 1 / 2 := min_le_left _ _
  have hαt_scale : 16384 * B_t * α_t ≤ ε_t := by
    have hle : α_t ≤ ε_t / (16384 * B_t) := min_le_right _ _
    calc 16384 * B_t * α_t ≤ 16384 * B_t * (ε_t / (16384 * B_t)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε_t := by field_simp [hBt0.ne']
  have hαt_le_eps : α_t ≤ ε_t := by
    have h1 : 1 ≤ 16384 * B_t := by nlinarith
    nlinarith
  have halt_ev := Renorm.Visits.LocalCubic.Target.alternative
    hinf.exceptional_mem hamp hεg hA0 hq₀ hBt hαt0 hαt_half hαt_scale
  have hall_ev := hpaths_ev.and (harc_ev.and halt_ev)
  refine ((hlog hinf hamp K r hK hr).and_eventually hall_ev).mono fun n ⟨hn, hpg, hag, halt⟩ ↦ ?_
  obtain ⟨hrn, hdynA, hsh, hflat, hbranch⟩ := hn
  refine ⟨hrn, hdynA, hsh, hflat, ?_⟩
  by_cases hgt : θ < ‖dyn c (n + 1)‖
  · left
    refine ⟨hgt, hdynA, fun hgain ↦ ⟨hpg hdynA hgain, hag hdynA hgain, ?_⟩⟩
    rcases halt hdynA hgain with hinit | ⟨k, hqk, hflat_k⟩
    · exact Or.inl hinit
    · exact Or.inr (hflat_k.repeat_at hinf.exceptional_mem.2 hqk hBt hαt_le_eps hBt_eps)
  · right
    have hle : ‖dyn c (n + 1)‖ ≤ θ := not_lt.mp hgt
    have hle0 : ‖dyn c (n + 1)‖ ≤ θ₀ := hle.trans (min_le_left _ _)
    have hlep : ‖dyn c (n + 1)‖ ≤ η_p := hle.trans (min_le_right _ _)
    rcases hbranch with ⟨hgt0, _⟩ | ⟨_, hsp_n, hrest⟩
    · exact absurd hle0 (not_le.mpr hgt0)
    · exact ⟨hle, hweak_p hinf.exceptional_mem.2 hlep, hsp_n, hrest⟩

/-- Fuses `LocalCubicAbundance.gains` with `RimReturnGapSweepSingle.single` on
`InfiniteReturns c ∧ ¬Ample c`: at every eventually large `Shielded c n B` proximity-drop
scale `(1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1)`, BOTH
`ContactsAtScale.Single c n m T_s K_s` AND a deep earlier `LocalCubic.Tail` witness `j < n`
with `q * (m * (j + 1)) ≤ n`, `‖critical j c‖ ≤ C * ‖critical n c‖`, and `ε ≤ ‖dyn c (j + 1)‖`
hold simultaneously. -/
public theorem shielded_proximity_drop_local_cubic_abundance_and_single
    {B δ : ℝ} {m q k : ℕ}
    (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 0 < k) :
    ∃ C T_c ε T_s K_s : ℝ, 1 ≤ C ∧ 1 ≤ T_c ∧ 0 < ε ∧ 1 ≤ T_s ∧ 0 < K_s ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
        ∀ᶠ n : ℕ in atTop,
          Shielded c n B →
          (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) →
          ContactsAtScale.Single c n m T_s K_s ∧
          ∃ j < n, q * (m * (j + 1)) ≤ n ∧
            ‖critical j c‖ ≤ C * ‖critical n c‖ ∧
            ε ≤ ‖dyn c (j + 1)‖ ∧
            ∃ I, Renorm.Visits.LocalCubic.Tail c n j m T_c I := by
  obtain ⟨C, T_c, ε, hC, hTc, hε, hgains⟩ :=
    Renorm.Visits.LocalCubic.gains m q hB hδ hk
  obtain ⟨T_s, K_s, hTs, hKs, hsingle⟩ := RigidReturn.Sweep.single hB hδ m hk
  refine ⟨C, T_c, ε, T_s, K_s, hC, hTc, hε, hTs, hKs, fun {c} hinf hamp ↦ ?_⟩
  filter_upwards [hgains hinf.exceptional_mem.2 hamp, hsingle hinf hamp] with n hg hs
  intro hsh hdrop
  exact ⟨hs hsh hdrop, hg hsh hdrop⟩

/-! ### 3. `RescaleCircuitWindow` & `RescaleMotionRigidity` on `Contacts.Deep` scales -/

/-- Fuses `RescaleCircuitWindow.multiples` with `RescalePowerWindow.multiples` on
`InfiniteReturns c ∧ ¬Ample c`: uniform `B ≥ 1` such that eventually at every
`Contacts.Deep c n B` scale with `‖dyn c (n + 1)‖ ≤ A`, BOTH no proximity drop occurs at
period `k * (n + 1)` AND every compact preconnected `S` with `c ∈ S ⊆ closedBall c (L * D)` and
`∀ y ∈ S, clear y D n` avoids all hyperbolic centers of period `< k * (n + 1)` inside `solid S`. -/
public theorem circuit_multiples_and_power_window_of_not_ample
    {L A δ : ℝ} {k : ℕ}
    (hL : 1 ≤ L) (hA : 1 ≤ A) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → Contacts.Deep c n B →
        proximity c (n - 1) < (1 + δ) * proximity c (k * (n + 1) - 1) ∧
        ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
          c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y D n) →
          ∀ x ∈ solid S, ∀ i < k * (n + 1), critical i x ≠ 0 := by
  obtain ⟨B₁, hB₁, hcirc⟩ := Span.Circuit.multiples hL hA k
  obtain ⟨B₂, hB₂, hpow⟩ := Span.Powers.multiples hk hA hδ
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} hinf hamp ↦ ?_⟩
  filter_upwards [hcirc hinf.exceptional_mem hamp, hpow hinf.exceptional_mem.2 hamp] with n hc hp
  intro hdyn hdeep
  have hdeep₁ : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (norm_nonneg _)).trans (hdeep i hi)
  have hdeep₂ : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) (norm_nonneg _)).trans (hdeep i hi)
  exact ⟨hp hdeep₂ hdyn, hc hdyn hdeep₁⟩

/-- Fuses `RescaleCircuitWindow.multiples` with `RescaleMotionRigidity.rigidity` on
`c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧ ¬Ample c`: uniform `B ≥ 1` giving both
`solid S` hyperbolic center exclusion through period `k * (n + 1)` (at bounded-`dyn` deep scales)
AND uniform `model n` rigidity on `(1 + δ) * dist a c ≤ proximity c n` (at `Clear.Core` deep scales). -/
public theorem circuit_multiples_and_motion_rigidity_on_frontier_of_not_ample
    {L A δ ε : ℝ} {k : ℕ}
    (hL : 1 ≤ L) (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ},
      c ∈ frontier MandelbrotArea.M → InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B →
        (‖dyn c (n + 1)‖ ≤ A →
          ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
            c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y D n) →
            ∀ x ∈ solid S, ∀ i < k * (n + 1), critical i x ≠ 0) ∧
        (∀ {R : ℝ} {S' : Set ℂ}, Clear.Core c n R S' →
          ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n →
            dist (model n a) (model n c) < ε) := by
  obtain ⟨B₁, hB₁, hcirc⟩ := Span.Circuit.multiples hL hA k
  obtain ⟨B₂, hB₂, hrig⟩ := Span.Motion.rigidity hδ hε
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} hfr hinf hamp ↦ ?_⟩
  filter_upwards [hcirc hinf.exceptional_mem hamp, hrig hfr hamp] with n hc hr
  intro hdeep
  have hdeep₁ : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (norm_nonneg _)).trans (hdeep i hi)
  have hdeep₂ : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) (norm_nonneg _)).trans (hdeep i hi)
  exact ⟨fun hdyn ↦ hc hdyn hdeep₁, fun hcore ↦ hr hcore hdeep₂⟩

/-! ### 4. Planar zero-area (`volume = 0`) criteria from frontier coverage leaves -/

/-- Planar zero-area criterion from `RimReturnGapPowerArcGain.coverage`:
parameters with `InfiniteReturns c` that frequently exhibit `‖dyn c (n + 1)‖ ≤ A`,
fixed contact gain `ε ≤ Contacts.gain c n`, `¬LocalCubic.Target.Initial c n q α`, and
`¬Cross c n (n / q) (α / 100000000 / 32) δ` have planar measure zero. -/
public theorem infiniteReturns_not_initial_and_not_cross_null
    {ε A α δ : ℝ} {q : ℕ}
    (hε : 0 < ε) (hA : 0 < A) (hq : 0 < q) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) (hδ_le : 4 * δ ≤ α / 100000000 / 32) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧
        ¬Renorm.Visits.LocalCubic.Target.Initial c n q α ∧
        ¬Cross c n (n / q) (α / 100000000 / 32) δ} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, hfreq⟩ ↦ ?_) infiniteReturns_ample_null
  exact ⟨hinf, Power.Arc.coverage hinf.exceptional_mem hε hA hq hα0 hα1 hδ hδ_le hfreq⟩

/-- Planar zero-area criterion from `LocalCubic.Target.alternative` + `Flat.repeat_at`:
parameters with `InfiniteReturns c` that frequently exhibit `‖dyn c (n + 1)‖ ≤ A`,
fixed contact gain `δ ≤ Contacts.gain c n`, `¬LocalCubic.Target.Initial c n q ε`, and
`¬LocalCubic.Target.Repeat c n q ε` have planar measure zero. -/
public theorem infiniteReturns_not_initial_and_not_repeat_null
    {δ A ε : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hq : 0 < q) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
        ¬Renorm.Visits.LocalCubic.Target.Initial c n q ε ∧
        ¬Renorm.Visits.LocalCubic.Target.Repeat c n q ε} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, hfreq⟩ ↦ ?_) infiniteReturns_ample_null
  refine ⟨hinf, ?_⟩
  by_contra hamp
  let B_t : ℝ := max 1 (2 / ε)
  have hBt : 1 ≤ B_t := le_max_left _ _
  have hBt0 : 0 < B_t := one_pos.trans_le hBt
  have hBt_eps : 1 < B_t * ε := by
    have h2 : 2 / ε ≤ B_t := le_max_right _ _
    have hmul : 2 ≤ B_t * ε := by
      calc (2 : ℝ) = (2 / ε) * ε := by field_simp [hε.ne']
        _ ≤ B_t * ε := mul_le_mul_of_nonneg_right h2 hε.le
    linarith
  let α_t : ℝ := min (1 / 2) (ε / (16384 * B_t))
  have hαt0 : 0 < α_t := by unfold α_t; positivity
  have hαt_half : α_t ≤ 1 / 2 := min_le_left _ _
  have hαt_scale : 16384 * B_t * α_t ≤ ε := by
    have hle : α_t ≤ ε / (16384 * B_t) := min_le_right _ _
    calc 16384 * B_t * α_t ≤ 16384 * B_t * (ε / (16384 * B_t)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε := by field_simp [hBt0.ne']
  have hαt_le_eps : α_t ≤ ε := by
    have h1 : 1 ≤ 16384 * B_t := by nlinarith
    nlinarith
  obtain ⟨n, ⟨hdyn, hgain, hni, hnr⟩, halt⟩ :=
    (hfreq.and_eventually (Renorm.Visits.LocalCubic.Target.alternative
      hinf.exceptional_mem hamp hδ hA hq hBt hαt0 hαt_half hαt_scale)).exists
  rcases halt hdyn hgain with hinit | ⟨k, hqk, hflat⟩
  · exact hni hinit
  · exact hnr (hflat.repeat_at hinf.exceptional_mem.2 hqk hBt hαt_le_eps hBt_eps)

/-- Planar zero-area criterion from `RimReturnGapPowerArcPaths.gain_paths`:
parameters with `InfiniteReturns c` that frequently exhibit `‖dyn c (n + 1)‖ ≤ A`,
fixed contact gain `ε ≤ Contacts.gain c n`, and `¬Paths c n q T δ` have planar measure zero. -/
public theorem infiniteReturns_not_paths_null
    {ε A T δ : ℝ} {q : ℕ}
    (hε : 0 < ε) (hA : 0 < A) (hq : 0 < q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧ ¬Paths c n q T δ} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, hfreq⟩ ↦ ?_) infiniteReturns_ample_null
  refine ⟨hinf, ?_⟩
  by_contra hamp
  obtain ⟨n, ⟨hdyn, hgain, hnp⟩, hpg⟩ :=
    (hfreq.and_eventually (gain_paths hinf.exceptional_mem hamp hε hA hq hδ0 hδ1 T)).exists
  exact hnp (hpg hdyn hgain)

/-- Planar zero-area criterion from `RescaleCircuitWindow.multiples`:
parameters with `InfiniteReturns c` that, for every `B ≥ 1`, frequently exhibit a bounded-`dyn`
`Contacts.Deep c n B` scale with a compact preconnected `S` (`c ∈ S ⊆ closedBall c (L * D)`,
`∀ y ∈ S, clear y D n`) whose `solid S` contains a hyperbolic center of period `< k * (n + 1)`
have planar measure zero. -/
public theorem infiniteReturns_circuit_center_hit_null
    {L A : ℝ} {k : ℕ} (hL : 1 ≤ L) (hA : 1 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ Contacts.Deep c n B ∧
        ∃ (D : ℝ) (S : Set ℂ), 0 < D ∧ IsCompact S ∧ IsPreconnected S ∧
          c ∈ S ∧ S ⊆ closedBall c (L * D) ∧ (∀ y ∈ S, clear y D n) ∧
          ∃ x ∈ solid S, ∃ i < k * (n + 1), critical i x = 0} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, hhit⟩ ↦ ?_) infiniteReturns_ample_null
  refine ⟨hinf, ?_⟩
  by_contra hamp
  obtain ⟨B, hB, hcirc⟩ := Span.Circuit.multiples hL hA k
  obtain ⟨n, ⟨hdyn, hdeep, D, S, hD, hK, hP, hcS, hsub, hcl, x, hx, i, hi, hcrit⟩, hc⟩ :=
    ((hhit B hB).and_eventually (hcirc hinf.exceptional_mem hamp)).exists
  exact hc hdyn hdeep hD hK hP hcS hsub hcl x hx i hi hcrit

/-- Planar zero-area criterion from `RescaleMotionRigidity.rigidity`:
frontier parameters with `InfiniteReturns c` that, for every `B ≥ 1`, frequently exhibit
`Clear.Core c n R S ∧ Contacts.Deep c n B` together with a point `a` in the
`(1 + δ)`-shrunk proximity disk whose `model n` image moves by at least `ε`
have planar measure zero. -/
public theorem infiniteReturns_frontier_motion_nonrigid_null
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧ c ∈ frontier MandelbrotArea.M ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        ∃ (R : ℝ) (S : Set ℂ), Clear.Core c n R S ∧ Contacts.Deep c n B ∧
          ∃ a : ℂ, (1 + δ) * dist a c ≤ proximity c n ∧
            ε ≤ dist (model n a) (model n c)} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, hfr, hnon⟩ ↦ ?_) infiniteReturns_ample_null
  refine ⟨hinf, ?_⟩
  by_contra hamp
  obtain ⟨B, hB, hrig⟩ := Span.Motion.rigidity hδ hε
  obtain ⟨n, ⟨R, S, hcore, hdeep, a, ha, hdist⟩, hr⟩ :=
    ((hnon B hB).and_eventually (hrig hfr hamp)).exists
  exact hdist.not_gt (hr hcore hdeep a ha)

/-- Planar zero-area criterion from `LocalCubic.Rate.coverage`:
parameters with `InfiniteReturns c` that admit arbitrarily small bounded-`dyn` clear/delayed
compact preconnected enclosures `S` whose `solid S` contains a hyperbolic center of period `≤ n`
have planar measure zero. -/
public theorem infiniteReturns_local_cubic_rate_center_hit_null
    {L A : ℝ} {q : ℕ} (hL : 1 ≤ L) (hq : 0 < q) (hA : 1 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D : ℝ) (S : Set ℂ),
        0 < D ∧ D < δ ∧ S ⊆ closedBall c (L * D) ∧ IsPreconnected S ∧
        IsCompact S ∧ c ∈ S ∧
        (∀ y ∈ S, clear y (3 * D) (n + 1)) ∧
        (∀ y ∈ S, ∀ z ∈ ball y (2 * D), Renorm.Visits.LocalCubic.Rate.Delayed z n q) ∧
        ‖dyn c (n + 1)‖ ≤ A ∧
        ∃ x ∈ solid S, ∃ i ≤ n, critical i x = 0} = 0 := by
  refine measure_mono_null (fun c ⟨hinf, hhit⟩ ↦ ?_) infiniteReturns_ample_null
  exact ⟨hinf, Renorm.Visits.LocalCubic.Rate.coverage hinf.exceptional_mem.2 hL hq hA hhit⟩

end

end MandelbrotArea.Periods
