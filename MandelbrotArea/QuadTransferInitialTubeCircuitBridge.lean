module

public import MandelbrotArea.QuadTransferSurgeryModelBridge
public import MandelbrotArea.SurgeryInitialTubeGain
public import MandelbrotArea.LocalCubicAbundance
public import MandelbrotArea.LocalCubicTargetCoverage
public import MandelbrotArea.RimReturnGapPowerArcWide
public import MandelbrotArea.RescaleCircuitWindow
public import MandelbrotArea.RescalePassageProject
public import MandelbrotArea.RescaleClusterTest
public import MandelbrotArea.RescaleCrowdWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Initial-Tube Gain, Local-Cubic Abundance, and Circuit/Passage/Cluster Bridges (Pass 25)

This module bridges the prebuilt `SurgeryInitialTube*` (`SurgeryInitialTubeGain`),
`LocalCubicAbundance` / `LocalCubicTargetCoverage`, `RescaleCrowdWindow`, and
`RescaleCircuitWindow` / `RescalePassageProject` / `RescaleClusterTest` frontier chains
into Pass 24's `Shielded` / `Contacts.Deep` / frontier-model framework:

1. **Initial-Tube Gain & Fixed-Gain Obstructions:**
   - `deep_bounded_dyn_gain_small_of_not_ample`: on `c ∈ exceptional ∧ ¬Ample c`,
     `Surgery.InitialTube.early` forces `Contacts.gain c n < δ` at every `Contacts.Deep c n K`
     scale with `‖dyn c (n + 1)‖ ≤ A` (killing fixed gain at all deep scales).
   - `fixed_gain_early_spans_run_pair_far_of_not_ample`: on `InfiniteReturns c ∧ ¬Ample c`,
     at `Shielded c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n`, simultaneously forces
     an arbitrarily early, arbitrarily smaller critical value (`Surgery.InitialTube.early`),
     `Arc.Spans` (`RimReturnGapPowerArcWide.gain_spans`), `LocalCubic.Target.Initial ∨ Run`,
     and Pass 24's `Surgery.EarlySplit.Pair` + prefix + far lower bound.
2. **Local-Cubic Abundance (`weak` & `gains`) + `RescaleCrowdWindow`:**
   - `shielded_small_dyn_local_cubic_tail_and_protected_witness`: fuses `LocalCubic.weak`
     with Pass 24's `shielded_small_dyn_sublinear_protected_witness_and_cap` on Branch (b).
   - `shielded_proximity_drop_local_cubic_tail_and_many_of_not_ample`: fuses
     `LocalCubic.gains` with `RescaleCrowdWindow.multiples` (`Crowd.Many`) at proximity-drop
     `Shielded` scales.
3. **Frontier `Contacts.Deep` & `Shielded` Circuit/Passage/Cluster Bridges:**
   - `frontier_deep_model_escape_or_flat_with_circuit_window_and_quiet_gain_of_not_ample`:
     upgrades Pass 24's `Clear.Core`-free frontier model dichotomy with quiet gain
     (`Contacts.gain c n < δ_g`) and `k_c * (n + 1)`-period center exclusion (`Circuit.window`).
   - `frontier_shielded_passage_projections_cluster_diameter_of_not_ample`: on
     `c ∈ frontier M ∧ ¬Ample c`, fuses `Passage.shorter`, `Passage.projections`,
     `ClusterPath.earlier`, and `ClusterPath.nearest` (`Diameter`) via `frontier_subset`
     and `boundary_centers`.
4. **Seven New Planar Zero-Area Criteria:**
   - `infiniteReturns_initial_tube_fixed_gain_null`
   - `infiniteReturns_deep_fixed_gain_null`
   - `infiniteReturns_fixed_gain_not_initial_not_run_null`
   - `infiniteReturns_circuit_window_multiples_center_hit_null`
   - `infiniteReturns_frontier_passage_shorter_center_hit_null`
   - `infiniteReturns_frontier_passage_not_projects_null`
   - `infiniteReturns_frontier_cluster_not_diameter_null`
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Surgery
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.Passage
open Renorm.Visits.Rescaling.Span.ClusterPath
open Renorm.Visits.LocalCubic
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact

/-! ### 1. Initial-Tube Gain & Fixed-Gain Obstructions -/

/-- On `c ∈ exceptional ∧ ¬Ample c`, `Surgery.InitialTube.early` kills fixed gain at every
`Contacts.Deep c n K` scale with `‖dyn c (n + 1)‖ ≤ A`: for every `δ > 0`, eventually
`Contacts.gain c n < δ`. -/
public theorem deep_bounded_dyn_gain_small_of_not_ample
    {c : ℂ} {K A δ : ℝ}
    (hs : c ∈ exceptional) (hna : ¬Ample c)
    (hK : 0 < K) (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      Contacts.Deep c n K → ‖dyn c (n + 1)‖ ≤ A → Contacts.gain c n < δ := by
  have hB : 1 ≤ max 1 (1 / K) := le_max_left _ _
  filter_upwards [Surgery.InitialTube.early hs hna one_pos hδ hA hB] with n hEarly
  intro hDeep hDyn
  by_contra hNotLt
  push Not at hNotLt
  obtain ⟨j, hjle, hjlt⟩ := hEarly hDyn hNotLt
  have hj : j < n := by omega
  have hD : K * ‖critical n c‖ ≤ ‖critical j c‖ := hDeep j hj
  have hinv : 1 / K ≤ max 1 (1 / K) := le_max_right _ _
  have h1 : ‖critical n c‖ ≤ (1 / K) * ‖critical j c‖ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hK, mul_comm]
    exact hD
  have h2 : (1 / K) * ‖critical j c‖ ≤ max 1 (1 / K) * ‖critical j c‖ :=
    mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  linarith

/-- On `InfiniteReturns c ∧ ¬Ample c`, at `Shielded c n B` fixed-gain bounded-derivative
scales (`‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n`), simultaneously force:
- an arbitrarily early, arbitrarily smaller critical value (`Surgery.InitialTube.early`),
- `Arc.Spans` (`RimReturnGapPowerArcWide.gain_spans`),
- `LocalCubic.Target.Initial ∨ LocalCubic.Target.Run` (`LocalCubicTargetRun.runs`), and
- Pass 24's `Surgery.EarlySplit.Pair` + prefix + far lower bound. -/
public theorem fixed_gain_early_spans_run_pair_far_of_not_ample
    {B B_e ε δ ε_t δ_sp : ℝ} {q q_e N : ℕ}
    (hB : 1 ≤ B) (hBe : 1 ≤ B_e) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4096)
    (hδ : 0 < δ) (hεt : 0 < ε_t) (hδsp0 : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1)
    (hq : 0 < q) (hqe : 0 < q_e) (hN : 0 < N) :
    ∃ T η C : ℝ, 1 ≤ T ∧ 0 < η ∧ 1 ≤ C ∧
      ∀ {c : ℂ} {A : ℝ},
        InfiniteReturns c → ¬Ample c → 0 < A →
        ∀ᶠ n : ℕ in atTop,
          ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n → Shielded c n B →
          (∃ j : ℕ, q_e * (j + 1) ≤ n ∧ B_e * ‖critical j c‖ < ‖critical n c‖) ∧
          Arc.Spans c n q δ_sp ∧
          (LocalCubic.Target.Initial c n q ε_t ∨ LocalCubic.Target.Run c n q N ε_t) ∧
          (∃ (i : ℕ), ∃ j < n / q, ∃ k : ℕ,
            Surgery.EarlySplit.Pair c n i j k T η ε ∧
            (∃ h < j, ‖critical h c‖ ≤ 32 * ‖critical n c‖) ∧
            (∀ ℓ : ℕ, j ≤ ℓ → ℓ ≤ n / q → ℓ < n →
              ‖critical n c‖ ≤ C * ‖critical (n - ℓ - 1) c‖)) := by
  obtain ⟨T, η, C, hT, hη, hC, hPF⟩ :=
    shielded_fixed_gain_pair_prefix_and_far_of_not_ample hB hε0 hε hδ
  refine ⟨T, η, C, hT, hη, hC, ?_⟩
  intro c A hinf hna hA
  filter_upwards [
    Surgery.InitialTube.early hinf.exceptional_mem hna hqe hδ hA hBe,
    Arc.gain_spans hinf.exceptional_mem hna hδ hA hq hδsp0 hδsp1,
    LocalCubic.Target.runs hinf.exceptional_mem hna hδ hA hεt hq hN,
    hPF hinf hna hA hq
  ] with n hEarly hSpans hRuns hPairFar
  intro hDyn hGain hSh
  exact ⟨hEarly hDyn hGain, hSpans hDyn hGain, hRuns hDyn hGain, hPairFar hDyn hGain hSh⟩

/-! ### 2. Local-Cubic Abundance (`weak` & `gains`) + `RescaleCrowdWindow` -/

/-- Branch (b) upgrade: at `Shielded c n B` with sufficiently small `‖dyn c (n + 1)‖ ≤ θ`,
unconditionally force BOTH `LocalCubic.weak`'s minimal return `j₀ ≤ n` with cubic share
bound and `LocalCubic.Tail c n j₀ m T_lc I`, AND Pass 24's sublinear `EarlySplit.Witness`
+ `Protected` + `‖dyn c (j + 1)‖ ≤ K_cap * δ` + `Lift` + `Record.Controlled` + `Site` cap. -/
public theorem shielded_small_dyn_local_cubic_tail_and_protected_witness
    {B δ : ℝ} {q m : ℕ}
    (hB : 1 ≤ B) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hq : 0 < q) (hm : 0 < m) :
    ∃ (T_lc T γ θ K_cap θ_c : ℝ) (N_b N_c : ℕ),
      1 ≤ T_lc ∧ 1 ≤ T ∧ 0 < γ ∧ 0 < θ ∧ 1 ≤ K_cap ∧ 0 < θ_c ∧
      ∀ {c : ℂ} {n : ℕ},
        InfiniteReturns c → Shielded c n B → ‖dyn c (n + 1)‖ ≤ θ →
        (∃ j₀ ≤ n, ‖critical j₀ c‖ < 16 * ‖critical n c‖ ∧
          (∀ i < j₀, 16 * ‖critical n c‖ ≤ ‖critical i c‖) ∧
          LocalCubic.share (j₀ + 1) (n + 1) ^ 3 ≤ 4096 * ‖dyn c (n + 1)‖ ∧
          ∃ I, LocalCubic.Tail c n j₀ m T_lc I) ∧
        (∃ j < n / q, ∃ (i : ℕ) (R : ℝ) (g : ℂ → ℂ),
          δ * ‖critical n c‖ ≤ R ∧ R ≤ 2 * δ * ‖critical n c‖ ∧
          Surgery.EarlySplit.Witness c n j i T δ γ ∧
          Power.Contact.Protected c n j R γ g ∧
          ‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖ ∧
          ‖dyn c (j + 1)‖ ≤ K_cap * δ ∧
          (θ_c * (δ / 2) * ((j : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖) ∧
          (∃ G : ℂ → ℂ, Power.Contact.Lift c n j g G ((δ / 2) * ‖critical n c‖ ^ 2) ∧
            ∀ {x : ℂ} {k l : ℕ} {L K T_r ρ : ℝ},
              Power.Record c x G k (j + 1) l L ((δ / 2) * ‖critical n c‖ ^ 2) K T_r ρ →
              Power.Record.Controlled c G (j + 1) l K L N_b) ∧
          (∀ {l : ℕ} {ι : Type} [Fintype ι] {t : ι → ℕ},
            Injective t →
            (∀ u, l ≤ t u ∧ t u - l ≤ j ∧ Power.Contact.Site c g j (t u) ∧
              ‖dyn c (t u)‖ ≤ 64 * ‖dyn c l‖ ∧ ‖dyn c l‖ ≤ 64 * ‖dyn c (t u)‖) →
            Fintype.card ι ≤ N_c)) := by
  obtain ⟨T_lc, hTlc, hWeak⟩ := LocalCubic.weak m hB
  obtain ⟨T, γ, θ₁, K_cap, θ_c, N_b, N_c, hT, hγ, hθ₁, hKcap, hθc, hWit⟩ :=
    shielded_small_dyn_sublinear_protected_witness_and_cap hB hδ0 hδ hq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hθ₂ : 0 < 1 / (8192 * (m : ℝ) ^ 3) := by positivity
  let θ := min θ₁ (1 / (8192 * (m : ℝ) ^ 3))
  refine ⟨T_lc, T, γ, θ, K_cap, θ_c, N_b, N_c, hTlc, hT, hγ, lt_min hθ₁ hθ₂, hKcap, hθc, ?_⟩
  intro c n hinf hSh hDyn
  have hDyn1 : ‖dyn c (n + 1)‖ ≤ θ₁ := hDyn.trans (min_le_left _ _)
  have hDyn2 : 4096 * (m : ℝ) ^ 3 * ‖dyn c (n + 1)‖ < 1 := by
    have hle : ‖dyn c (n + 1)‖ ≤ 1 / (8192 * (m : ℝ) ^ 3) := hDyn.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4096 * (m : ℝ) ^ 3)
    have hhalf : 4096 * (m : ℝ) ^ 3 * (1 / (8192 * (m : ℝ) ^ 3)) = 1 / 2 := by
      field_simp [hm_pos.ne']
      ring
    linarith
  exact ⟨hWeak hinf.exceptional_mem.2 hSh hDyn2, hWit hinf hSh hDyn1⟩

/-- Proximity-drop `Shielded` upgrade on `c ∈ exceptional ∧ ¬Ample c`:
simultaneously forces `LocalCubic.gains` (sublinear `j` with `‖dyn c (j + 1)‖ ≥ ε` and
`LocalCubic.Tail c n j m T I`) AND `RescaleCrowdWindow.multiples` (`Crowd.Many c n N L`). -/
public theorem shielded_proximity_drop_local_cubic_tail_and_many_of_not_ample
    {B δ : ℝ} {m q k N : ℕ}
    (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 0 < k) :
    ∃ C T ε L : ℝ, 1 ≤ C ∧ 1 ≤ T ∧ 0 < ε ∧ 1 ≤ L ∧
      ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
        ∀ᶠ n : ℕ in atTop,
          Shielded c n B →
          (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) →
          (∃ j < n, q * (m * (j + 1)) ≤ n ∧ ‖critical j c‖ ≤ C * ‖critical n c‖ ∧
            ε ≤ ‖dyn c (j + 1)‖ ∧ ∃ I, LocalCubic.Tail c n j m T I) ∧
          Rescaling.Span.Crowd.Many c n N L := by
  obtain ⟨C, T, ε, hC, hT, hε, hGains⟩ := LocalCubic.gains m q hB hδ hk
  obtain ⟨L, hL, hMany⟩ := Rescaling.Span.Crowd.multiples N hk hB hδ
  refine ⟨C, T, ε, L, hC, hT, hε, hL, ?_⟩
  intro c hs hna
  filter_upwards [hGains hs.2 hna, hMany hs hna] with n hG hM
  intro hSh hDrop
  exact ⟨hG hSh hDrop, hM hSh hDrop⟩

/-! ### 3. Frontier `Contacts.Deep` & `Shielded` Circuit/Passage/Cluster Bridges -/

/-- Frontier `Contacts.Deep` master upgrade (still `Clear.Core`-free):
fuses Pass 24's frontier escape-vs-flatness + barrier + sample-disk + branch-radius
dichotomy with quiet gain (`Contacts.gain c n < δ_g`) and `Circuit.window` (`k_c * (n + 1)`-period
center exclusion on `solid S` for every compact preconnected `9 * D`-clear `S ⊆ closedBall c (L_c * D)`). -/
public theorem frontier_deep_model_escape_or_flat_with_circuit_window_and_quiet_gain_of_not_ample
    {A δ ε δ_i ε_s δ_g L_c : ℝ} {k j k_c : ℕ}
    (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) (hδi0 : 0 < δ_i) (hδi1 : δ_i < 1)
    (hεs : 0 < ε_s) (hδg : 0 < δ_g) (hLc : 1 ≤ L_c) :
    ∃ B T_s L : ℝ, 1 ≤ B ∧ 1 ≤ T_s ∧ 1 ≤ L ∧
      ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          Contacts.gain c n < δ_g ∧
          (∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
            c ∈ S → S ⊆ closedBall c (L_c * D) → (∀ y ∈ S, clear y (9 * D) (n + 1)) →
            ∀ x ∈ solid S, ∀ i < k_c * (n + 1), critical i x ≠ 0) ∧
          (∀ a : ℂ, ∀ i < k * (n + 1), critical i a = 0 →
            proximity c n < (1 + δ) * dist a c) ∧
          (∀ a ∈ ball c (proximity c n / (1 + δ)),
            sample n j a ≠ 0 ∧ ‖sample n j a‖ ≤ T_s ∧
              ‖sample n j a - critical j (model n a)‖ ≤ ε_s ∧
              ‖critical j (model n a)‖ ≤ T_s + ε_s) ∧
          (∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n →
            critical n a ≠ 0 ∧ ‖dyn a (n + 1)‖ ≤ L ∧
              (a ∉ interior MandelbrotArea.M → ¬closedBall (model n a) (32 * δ_i) ⊆ MandelbrotArea.M)) ∧
          (∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100 * ‖critical n c‖ ∧
            (quad c)^[n + 1] z = 0 ∧
            proximity c n ≤ Ramified.reach c z (n + 1) ∧
            Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n) ∧
          ((model n c ∉ MandelbrotArea.M ∧ (1 / 1024 : ℝ) < ‖model n c‖ ∧ ‖model n c‖ ≤ A ∧
              ‖critical j (model n c)‖ ≤ T_s + ε_s) ∨
            (((1 / 1024 : ℝ) < ‖model n c‖ ∧ ‖model n c‖ ≤ A) ∧
              ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε)) := by
  obtain ⟨B₁, T_s, L, hB₁, hTs, hL, hFr⟩ :=
    frontier_deep_model_escape_or_flat_with_barrier_sampling_radius_of_not_ample
      (k := k) (j := j) hA hδ hε hδi0 hδi1 hεs
  obtain ⟨B₂, hB₂, hWin⟩ := Circuit.window hLc hA k_c
  let B := max B₁ B₂
  have hB : 1 ≤ B := hB₁.trans (le_max_left _ _)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨B, T_s, L, hB, hTs, hL, ?_⟩
  intro c hfr hna
  have hexc : c ∈ exceptional := frontier_subset hfr
  filter_upwards [
    hFr hfr hna,
    hWin hexc.2 hna,
    deep_bounded_dyn_gain_small_of_not_ample hexc hna hBpos hApos hδg
  ] with n hF hW hG
  intro hDeep hDyn
  have hDeep1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (norm_nonneg _)).trans (hDeep i hi)
  have hDeep2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) (norm_nonneg _)).trans (hDeep i hi)
  obtain ⟨hBar, hSam, hRad, hReach, hDich⟩ := hF hDeep1 hDyn
  exact ⟨hG hDeep hDyn, hW hDyn hDeep2, hBar, hSam, hRad, hReach, hDich⟩

/-- Frontier `Shielded` Passage + ClusterPath bundle on `c ∈ frontier M ∧ ¬Ample c`:
via `frontier_subset` and `boundary_centers`, simultaneously yields `Passage.shorter`,
`Passage.projections`, `ClusterPath.earlier`, and `ClusterPath.nearest` (`Diameter`). -/
public theorem frontier_shielded_passage_projections_cluster_diameter_of_not_ample
    {c : ℂ} {B L A ε : ℝ}
    (hfr : c ∈ frontier MandelbrotArea.M) (hna : ¬Ample c)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hA : 1 ≤ A) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Shielded c n B →
      (∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y D n) →
        ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) ∧
      (∀ y : ℂ, (∃ i ≤ n, critical i y = 0) →
        dist y c ≤ A * proximity c (n - 1) → Passage.Projects c y n ε) ∧
      (∀ a : ℂ, (∃ i ≤ n, critical i a = 0) →
        dist c a ≤ L * proximity c n →
        ClusterPath.Crosses (ClusterPath.prior n) a
          (dist c a - proximity c n) (dist c a + proximity c n) (ε * proximity c n)) ∧
      (∀ a : ℂ, (∃ i ≤ n, critical i a = 0) →
        dist c a = proximity c n → ClusterPath.Diameter c a n ε) := by
  have hexc : c ∈ exceptional := frontier_subset hfr
  have hcl : c ∈ closure centers := boundary_centers hfr
  filter_upwards [
    Passage.shorter hexc hna hcl hB hL,
    Passage.projections hexc hna hcl hB hA hε0 hε1,
    ClusterPath.earlier hexc hna hcl hB hL hε0 hε1,
    ClusterPath.nearest hexc hna hcl hB hε0 hε1
  ] with n hSh hPr hEa hNe
  intro hShield
  exact ⟨hSh hShield, hPr hShield, hEa hShield, hNe hShield⟩

/-! ### 4. Seven New Planar Zero-Area Criteria -/

/-- Zero-area criterion from `Surgery.InitialTube.coverage`: fixed-gain bounded-derivative
returns where all sublinearly earlier critical values stay `≥ ‖critical n c‖ / B`. -/
public theorem infiniteReturns_initial_tube_fixed_gain_null
    {q : ℕ} {δ A B : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hA : 0 < A) (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
        ∀ j : ℕ, q * (j + 1) ≤ n → ‖critical n c‖ ≤ B * ‖critical j c‖} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, Surgery.InitialTube.coverage hc.1.exceptional_mem hq hδ hA hB hc.2⟩

/-- Zero-area criterion for fixed-gain bounded-derivative `Contacts.Deep c n K` returns. -/
public theorem infiniteReturns_deep_fixed_gain_null
    {δ A K : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hK : 0 < K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧ Contacts.Deep c n K} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hDeep⟩, hSmall⟩ :=
    (hc.2.and_eventually
      (deep_bounded_dyn_gain_small_of_not_ample hc.1.exceptional_mem hna hK hA hδ)).exists
  exact hGain.not_gt (hSmall hDeep hDyn)

/-- Zero-area criterion from `LocalCubic.Target.coverage`: fixed-gain bounded-derivative
returns with neither `LocalCubic.Target.Initial` nor `LocalCubic.Target.Run`. -/
public theorem infiniteReturns_fixed_gain_not_initial_not_run_null
    {δ A ε : ℝ} {q N : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) (hN : 0 < N) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
        ¬LocalCubic.Target.Initial c n q ε ∧ ¬LocalCubic.Target.Run c n q N ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, LocalCubic.Target.coverage hc.1.exceptional_mem hδ hA hε hq hN hc.2⟩

/-- Zero-area criterion from `Circuit.window`: `Contacts.Deep` returns (for every `B ≥ 1`)
whose `9 * D`-clear compact preconnected loop `S ⊆ closedBall c (L * D)` encloses a center
of period `< k * (n + 1)` in `solid S`. -/
public theorem infiniteReturns_circuit_window_multiples_center_hit_null
    {L A : ℝ} {k : ℕ} (hL : 1 ≤ L) (hA : 1 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ Contacts.Deep c n B ∧
        ∃ (D : ℝ) (S : Set ℂ), 0 < D ∧ IsCompact S ∧ IsPreconnected S ∧
          c ∈ S ∧ S ⊆ closedBall c (L * D) ∧ (∀ y ∈ S, clear y (9 * D) (n + 1)) ∧
          ∃ x ∈ solid S, ∃ i < k * (n + 1), critical i x = 0} = 0 := by
  obtain ⟨B, hB, hWin⟩ := Circuit.window hL hA k
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hDeep, D, S, hD, hK, hConn, hcS, hSub, hClr, x, hx, i, hi, hZero⟩, hExcl⟩ :=
    ((hc.2 B hB).and_eventually (hWin hc.1.exceptional_mem.2 hna)).exists
  exact hExcl hDyn hDeep hD hK hConn hcS hSub hClr x hx i hi hZero

/-- Zero-area criterion from `Passage.shorter`: frontier `InfiniteReturns` parameters with
`Shielded` scales whose `D`-clear compact preconnected loop `S ⊆ closedBall c (L * D)`
encloses a center of period `≤ n` in `solid S`. -/
public theorem infiniteReturns_frontier_passage_shorter_center_hit_null
    {B L : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) :
    volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
        ∃ (D : ℝ) (S : Set ℂ), 0 < D ∧ IsCompact S ∧ IsPreconnected S ∧
          c ∈ S ∧ S ⊆ closedBall c (L * D) ∧ (∀ y ∈ S, clear y D n) ∧
          ∃ x ∈ solid S, ∃ i ≤ n, critical i x = 0} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.2.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hexc : c ∈ exceptional := frontier_subset hc.1
  have hcl : c ∈ closure centers := boundary_centers hc.1
  obtain ⟨n, ⟨hSh, D, S, hD, hK, hConn, hcS, hSub, hClr, x, hx, i, hi, hZero⟩, hExcl⟩ :=
    (hc.2.2.and_eventually (Passage.shorter hexc hna hcl hB hL)).exists
  exact hExcl hSh hD hK hConn hcS hSub hClr x hx i hi hZero

/-- Zero-area criterion from `Passage.projections`: frontier `InfiniteReturns` parameters
with `Shielded` scales where some period-`≤ n` center within `A * proximity c (n - 1)` fails
`Passage.Projects c y n ε`. -/
public theorem infiniteReturns_frontier_passage_not_projects_null
    {B A ε : ℝ} (hB : 1 ≤ B) (hA : 1 ≤ A) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
        ∃ y : ℂ, (∃ i ≤ n, critical i y = 0) ∧
          dist y c ≤ A * proximity c (n - 1) ∧ ¬Passage.Projects c y n ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.2.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hexc : c ∈ exceptional := frontier_subset hc.1
  have hcl : c ∈ closure centers := boundary_centers hc.1
  obtain ⟨n, ⟨hSh, y, hy, hdist, hNot⟩, hProj⟩ :=
    (hc.2.2.and_eventually (Passage.projections hexc hna hcl hB hA hε0 hε1)).exists
  exact hNot (hProj hSh y hy hdist)

/-- Zero-area criterion from `ClusterPath.coverage`: frontier `InfiniteReturns` parameters
with `Shielded` scales where a nearest period-`≤ n` center fails `ClusterPath.Diameter c a n ε`. -/
public theorem infiniteReturns_frontier_cluster_not_diameter_null
    {B ε : ℝ} (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
        ∃ a : ℂ, (∃ i ≤ n, critical i a = 0) ∧
          dist c a = proximity c n ∧ ¬ClusterPath.Diameter c a n ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.2.1.exceptional_mem.1, ClusterPath.coverage
    (frontier_subset hc.1) (boundary_centers hc.1) hB hε0 hε1 hc.2.2⟩

end
end MandelbrotArea.Periods
