module

public import MandelbrotArea.QuadTransferInitialTubeCircuitBridge
public import MandelbrotArea.SignedRescalingNull
public import MandelbrotArea.SingleBranchTransversalityNull
public import MandelbrotArea.LocalCubicRateCoverage
public import MandelbrotArea.RescalePassageMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Master Obstruction Equivalence, Passage Mesh, and Signed-Rescaling / Transversality Fusion (Pass 26)

This module fuses the prebuilt `SignedRescalingNull`, `SingleBranchTransversalityNull`,
`LocalCubicRateCoverage`, and `RescalePassageMesh` leaves with Passes 21–25:

1. **Frontier `Shielded` Passage Mesh Upgrade:**
   - `frontier_shielded_passage_mesh_projections_cluster_diameter_of_not_ample`: extends
     Pass 25's frontier `Shielded` bundle with `Passage.short_mesh` (earlier centers
     approach every concentric circle `sphere a r` of a nearest period-`≤ n` center `a`
     within `ε * proximity c n / 2`).
2. **`SignedRescalingNull` × Pass 24–25 Fusion:**
   - `signed_rescaling_shielded_fixed_gain_nested_early_spans_run_pair_of_not_ample`:
     fuses `Nested` with `Surgery.InitialTube.early`, `Arc.Spans`,
     `LocalCubic.Target.Initial ∨ Run`, and Pass 24's `EarlySplit.Pair` + prefix + far.
   - `nonAmple_leap_deep_and_guided_quiet_gain_and_deriv_floor`: unifies quiet gain
     across all three return classes (`Leap`, `Contacts.Deep`, and `Guided`) plus
     the uniform `Leap` derivative floor `1 < 64 * ‖dyn c (q + 1)‖`.
   - `nonAmple_deep_circuit_window_rate_and_quiet_gain`: fuses `Circuit.window`,
     `LocalCubic.Rate.excluded`, and Pass 25 quiet gain on `c ∈ exceptional ∧ ¬Ample c`.
3. **Master Exact `↔` Obstruction Equivalence:**
   - `infiniteReturns_null_iff_master_pass26_obstruction`: strengthens
     `SignedRescalingNull.infiniteReturns_null_iff_signed_rescaling_obstruction` with
     Pass 25 `Contacts.Deep` quiet gain, `Surgery.InitialTube.early`, `Arc.Spans`,
     `LocalCubic.Target.Initial ∨ Run`, `Circuit.window` multiples exclusion,
     `LocalCubic.Rate.excluded`, and the negation of
     `SingleBranchTransversalityNull.infiniteReturns_summable_single_branch_null`.
4. **Four New Planar Zero-Area Criteria:**
   - `infiniteReturns_frontier_passage_mesh_gap_null`
   - `infiniteReturns_shielded_proximity_drop_not_many_null`
   - `infiniteReturns_shielded_proximity_drop_no_local_cubic_tail_null`
   - `infiniteReturns_shielded_not_many_forward_proximity_drop_null`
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
open Renorm.Visits.Rescaling.Span.Signed
open Renorm.Visits.LocalCubic
open Renorm.Visits.Rescaling.Growth
open Ramified Ramified.Landing Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact

/-! ### 1. Frontier `Shielded` Passage Mesh Upgrade -/

/-- Frontier `Shielded` master bundle on `c ∈ frontier M ∧ ¬Ample c`:
extends Pass 25's `Passage.shorter` + `Passage.projections` + `ClusterPath.earlier` +
`ClusterPath.nearest` bundle with `Passage.short_mesh` (earlier period-`< n` centers
approach every concentric circle `sphere a r` around any nearest period-`≤ n` center `a`
for `r ∈ [ε * proximity c n, proximity c n]` within `ε * proximity c n / 2`). -/
public theorem frontier_shielded_passage_mesh_projections_cluster_diameter_of_not_ample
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
        dist c a = proximity c n → ClusterPath.Diameter c a n ε) ∧
      (∀ a : ℂ, dist c a = proximity c n → (∃ i ≤ n, critical i a = 0) →
        ∀ r : ℝ, ε * proximity c n ≤ r → r ≤ proximity c n →
          ∃ x : ℂ, (∃ i < n, critical i x = 0) ∧ |dist x a - r| < ε * proximity c n / 2) := by
  have hexc : c ∈ exceptional := frontier_subset hfr
  have hcl : c ∈ closure centers := boundary_centers hfr
  filter_upwards [
    frontier_shielded_passage_projections_cluster_diameter_of_not_ample hfr hna hB hL hA hε0 hε1,
    Passage.short_mesh hexc hna hcl hB hε0 hε1
  ] with n hBundle hMesh
  intro hShield
  obtain ⟨hSh, hPr, hEa, hNe⟩ := hBundle hShield
  exact ⟨hSh, hPr, hEa, hNe, hMesh hShield⟩

/-! ### 2. `SignedRescalingNull` × Pass 24–25 Fusion -/

/-- Fuses `SignedRescalingNull`'s `Nested` obstruction with Pass 25's fixed-gain bundle on
`InfiniteReturns c ∧ ¬Ample c`: at `Shielded c n B` fixed-gain bounded-derivative scales,
simultaneously forces `Nested c n m T_n`, `Surgery.InitialTube.early`, `Arc.Spans`,
`LocalCubic.Target.Initial ∨ Run`, and Pass 24's `EarlySplit.Pair` + prefix + far. -/
public theorem signed_rescaling_shielded_fixed_gain_nested_early_spans_run_pair_of_not_ample
    {B B_e ε δ ε_t δ_sp T_n : ℝ} {q q_e N m : ℕ}
    (hB : 1 ≤ B) (hBe : 1 ≤ B_e) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4096)
    (hδ : 0 < δ) (hεt : 0 < ε_t) (hδsp0 : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1)
    (hTn : 1 ≤ T_n) (hq : 0 < q) (hqe : 0 < q_e) (hN : 0 < N) :
    ∃ T η C : ℝ, 1 ≤ T ∧ 0 < η ∧ 1 ≤ C ∧
      ∀ {c : ℂ} {A : ℝ},
        InfiniteReturns c → ¬Ample c → 0 < A →
        ∀ᶠ n : ℕ in atTop,
          ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n → Shielded c n B →
          Nested c n m T_n ∧
          (∃ j : ℕ, q_e * (j + 1) ≤ n ∧ B_e * ‖critical j c‖ < ‖critical n c‖) ∧
          Arc.Spans c n q δ_sp ∧
          (LocalCubic.Target.Initial c n q ε_t ∨ LocalCubic.Target.Run c n q N ε_t) ∧
          (∃ (i : ℕ), ∃ j < n / q, ∃ k : ℕ,
            Surgery.EarlySplit.Pair c n i j k T η ε ∧
            (∃ h < j, ‖critical h c‖ ≤ 32 * ‖critical n c‖) ∧
            (∀ ℓ : ℕ, j ≤ ℓ → ℓ ≤ n / q → ℓ < n →
              ‖critical n c‖ ≤ C * ‖critical (n - ℓ - 1) c‖)) := by
  obtain ⟨T, η, C, hT, hη, hC, hFix⟩ :=
    fixed_gain_early_spans_run_pair_far_of_not_ample hB hBe hε0 hε hδ hεt hδsp0 hδsp1 hq hqe hN
  refine ⟨T, η, C, hT, hη, hC, ?_⟩
  intro c A hinf hna hA
  filter_upwards [
    nested hinf.exceptional_mem hna hA hδ B m hTn,
    hFix hinf hna hA
  ] with n hNest hF
  intro hDyn hGain hSh
  exact ⟨hNest hDyn hGain hSh, hF hDyn hGain hSh⟩

/-- Unified quiet-gain and derivative-floor theorem on `InfiniteReturns c ∧ ¬Ample c` across
all three return classes (`Leap`, `Contacts.Deep`, and `Guided`). -/
public theorem nonAmple_leap_deep_and_guided_quiet_gain_and_deriv_floor
    {c : ℂ} {A K δ η : ℝ}
    (hinf : InfiniteReturns c) (hna : ¬Ample c)
    (hA : 0 < A) (hK : 0 < K) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ B_leap : ℝ, 1 ≤ B_leap ∧
      (∀ᶠ q : ℕ in atTop, Leap c q B_leap →
        1 < 64 * ‖dyn c (q + 1)‖ ∧ (‖dyn c (q + 1)‖ ≤ A → Contacts.gain c q < δ)) ∧
      (∀ᶠ n : ℕ in atTop, Contacts.Deep c n K → ‖dyn c (n + 1)‖ ≤ A → Contacts.gain c n < δ) ∧
      (∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → Contacts.gain c k < δ) := by
  obtain ⟨B_leap, hBl, hLeap⟩ := isolated_gain hinf.exceptional_mem hna hδ hA
  exact ⟨B_leap, hBl, hLeap,
    deep_bounded_dyn_gain_small_of_not_ample hinf.exceptional_mem hna hK hA hδ,
    PhaseFlat.quiet hinf hna hη0 hη1 hδ⟩

/-- Unconditional (no `frontier M` assumption) fusion of `Circuit.window`,
`LocalCubic.Rate.excluded`, and Pass 25's `Contacts.Deep` quiet gain on
`c ∈ exceptional ∧ ¬Ample c`. -/
public theorem nonAmple_deep_circuit_window_rate_and_quiet_gain
    {L A δ_g : ℝ} {k q : ℕ}
    (hL : 1 ≤ L) (hA : 1 ≤ A) (hδg : 0 < δ_g) (hq : 0 < q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      (∃ δ_r : ℝ, 0 < δ_r ∧ ∀ {n : ℕ} {D : ℝ} {S : Set ℂ},
        0 < D → D < δ_r → S ⊆ closedBall c (L * D) → IsPreconnected S →
        IsCompact S → c ∈ S → (∀ y ∈ S, clear y (3 * D) (n + 1)) →
        (∀ y ∈ S, ∀ z ∈ ball y (2 * D), LocalCubic.Rate.Delayed z n q) → ‖dyn c (n + 1)‖ ≤ A →
        ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) ∧
      (∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        Contacts.gain c n < δ_g ∧
        ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
          c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y (9 * D) (n + 1)) →
          ∀ x ∈ solid S, ∀ i < k * (n + 1), critical i x ≠ 0) := by
  obtain ⟨B, hB, hWin⟩ := Circuit.window hL hA k
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨B, hB, ?_⟩
  intro c hexc hna
  refine ⟨LocalCubic.Rate.excluded hexc.2 hna hL hq hA, ?_⟩
  filter_upwards [
    deep_bounded_dyn_gain_small_of_not_ample hexc hna hBpos hApos hδg,
    hWin hexc.2 hna
  ] with n hG hW
  intro hDeep hDyn
  exact ⟨hG hDeep hDyn, hW hDyn hDeep⟩

/-! ### 3. Master Exact `↔` Obstruction Equivalence (Pass 26) -/

/-- Master exact equivalence strengthening
`SignedRescalingNull.infiniteReturns_null_iff_signed_rescaling_obstruction` with:
- Pass 25 `Contacts.Deep` quiet gain (`deep_bounded_dyn_gain_small_of_not_ample`),
- `Surgery.InitialTube.early` at fixed-gain bounded-derivative scales,
- `Arc.Spans` and `LocalCubic.Target.Initial ∨ Run` at fixed-gain scales,
- `Circuit.window` multiples center exclusion at `Contacts.Deep` scales,
- `LocalCubic.Rate.excluded` delayed-corridor center exclusion, and
- negation of `SingleBranchTransversalityNull.infiniteReturns_summable_single_branch_null`. -/
public theorem infiniteReturns_null_iff_master_pass26_obstruction :
    ∃ (A_sync A_pair B_pair A_res : ℝ),
      0 < A_sync ∧ 0 < A_pair ∧ 1 ≤ B_pair ∧ 1 ≤ A_res ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          ThickAt exceptional c ∧ Subexponential c ∧
          (∀ m : ℕ, Summable (fun U : ↑components ↦
            (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹)))) ∧
          Ramified.Landing.Synchronized c A_sync ∧
          PersistentPairs c ∧
          (∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
            ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A_pair B_pair ∧ Both c z n N ε) ∧
          (∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ℕ) (r : ℝ), 0 < r →
            ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A_res ∧ Shielded c n B ∧
              ∀ m ≤ M, proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)) ∧
          (∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ →
            ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → Contacts.gain c k < δ) ∧
          (∀ (A ε B T : ℝ) (m : ℕ), 0 < A → 0 < ε → 1 ≤ T →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → ε ≤ Contacts.gain c n →
              Shielded c n B → Nested c n m T) ∧
          (∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
            ∀ᶠ q in atTop, Leap c q B → 1 < 64 * ‖dyn c (q + 1)‖ ∧
              (‖dyn c (q + 1)‖ ≤ A → Contacts.gain c q < ε)) ∧
          (∀ᶠ n in atTop, ¬ ReturnJet.Reciprocal.Translation.GoodReturn c n) ∧
          (∀ K A δ : ℝ, 0 < K → 0 < A → 0 < δ →
            ∀ᶠ n in atTop, Contacts.Deep c n K → ‖dyn c (n + 1)‖ ≤ A → Contacts.gain c n < δ) ∧
          (∀ (q : ℕ) (δ A B : ℝ), 0 < q → 0 < δ → 0 < A → 1 ≤ B →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
              ∃ j : ℕ, q * (j + 1) ≤ n ∧ B * ‖critical j c‖ < ‖critical n c‖) ∧
          (∀ (q : ℕ) (δ A δ_sp : ℝ), 0 < q → 0 < δ → 0 < A → 0 < δ_sp → δ_sp ≤ 1 →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n → Arc.Spans c n q δ_sp) ∧
          (∀ (q N : ℕ) (δ A ε : ℝ), 0 < q → 0 < N → 0 < δ → 0 < A → 0 < ε →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
              LocalCubic.Target.Initial c n q ε ∨ LocalCubic.Target.Run c n q N ε) ∧
          (∀ (L A : ℝ) (k : ℕ), 1 ≤ L → 1 ≤ A → ∃ B : ℝ, 1 ≤ B ∧
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → Contacts.Deep c n B →
              ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
                c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y (9 * D) (n + 1)) →
                ∀ x ∈ solid S, ∀ i < k * (n + 1), critical i x ≠ 0) ∧
          (∀ (L A : ℝ) (q : ℕ), 1 ≤ L → 1 ≤ A → 0 < q →
            ∃ δ_r : ℝ, 0 < δ_r ∧ ∀ {n : ℕ} {D : ℝ} {S : Set ℂ},
              0 < D → D < δ_r → S ⊆ closedBall c (L * D) → IsPreconnected S →
              IsCompact S → c ∈ S → (∀ y ∈ S, clear y (3 * D) (n + 1)) →
              (∀ y ∈ S, ∀ z ∈ ball y (2 * D), LocalCubic.Rate.Delayed z n q) → ‖dyn c (n + 1)‖ ≤ A →
              ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) ∧
          ¬(Summable (fun k : ℕ ↦ ‖(dyn c k)⁻¹‖) ∧
            (1 : ℂ) + (∑' k : ℕ, (dyn c (k + 1))⁻¹) ≠ 0 ∧
            ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (B : ℝ),
              ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
                N ≤ q ∧ 0 < Δ ∧
                B ≤ Δ * ‖dyn c q‖ ∧
                ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672 ∧
                AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
                InjOn g (ball (critical q c) Δ) ∧
                g (critical q c) = c ∧
                (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y))} = 0) := by
  obtain ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, hiff⟩ :=
    infiniteReturns_null_iff_signed_rescaling_obstruction
  refine ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, ?_⟩
  constructor
  · intro h0
    exact measure_mono_null (fun c hc ↦ hc.1) h0
  · intro hmaster
    rw [hiff]
    let S_sb : Set ℂ := {c : ℂ | InfiniteReturns c ∧
      Summable (fun k : ℕ ↦ ‖(dyn c k)⁻¹‖) ∧
      (1 : ℂ) + (∑' k : ℕ, (dyn c (k + 1))⁻¹) ≠ 0 ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (B : ℝ),
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          N ≤ q ∧ 0 < Δ ∧
          B ≤ Δ * ‖dyn c q‖ ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672 ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧
          g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)}
    have hsb0 : volume S_sb = 0 := infiniteReturns_summable_single_branch_null
    refine measure_mono_null ?_ (measure_union_null hmaster hsb0)
    rintro c ⟨hinf, hcore, hth, hsub, hpot, hsync, hpp, hsb, hres, hgui, hnest, hleap, hng⟩
    by_cases htrans :
        Summable (fun k : ℕ ↦ ‖(dyn c k)⁻¹‖) ∧
        (1 : ℂ) + (∑' k : ℕ, (dyn c (k + 1))⁻¹) ≠ 0 ∧
        ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (B : ℝ),
          ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
            N ≤ q ∧ 0 < Δ ∧
            B ≤ Δ * ‖dyn c q‖ ∧
            ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672 ∧
            AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
            InjOn g (ball (critical q c) Δ) ∧
            g (critical q c) = c ∧
            (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)
    · exact Or.inr ⟨hinf, htrans⟩
    · left
      have hna : ¬Ample c := hcore.2.2.2.2.2.2
      refine ⟨hinf, hcore, hth, hsub, hpot, hsync, hpp, hsb, hres, hgui, hnest, hleap, hng,
        fun K A δ hK hA hδ ↦
          deep_bounded_dyn_gain_small_of_not_ample hinf.exceptional_mem hna hK hA hδ,
        fun q δ A B hq hδ hA hB ↦
          Surgery.InitialTube.early hinf.exceptional_mem hna hq hδ hA hB,
        fun q δ A δ_sp hq hδ hA hδsp0 hδsp1 ↦
          Arc.gain_spans hinf.exceptional_mem hna hδ hA hq hδsp0 hδsp1,
        fun q N δ A ε hq hN hδ hA hε ↦
          LocalCubic.Target.runs hinf.exceptional_mem hna hδ hA hε hq hN,
        fun L A k hL hA ↦ ?_,
        fun L A q hL hA hq ↦
          LocalCubic.Rate.excluded hinf.exceptional_mem.2 hna hL hq hA,
        htrans⟩
      obtain ⟨B, hB, hWin⟩ := Circuit.window hL hA k
      exact ⟨B, hB, hWin hinf.exceptional_mem.2 hna⟩

/-! ### 4. Four New Planar Zero-Area Criteria -/

/-- Zero-area criterion from `Passage.short_mesh`: frontier `InfiniteReturns` parameters
with `Shielded` scales where a nearest period-`≤ n` center `a` has a concentric annulus
`|dist x a - r| < ε * proximity c n / 2` (for `r ∈ [ε * proximity c n, proximity c n]`)
free of earlier centers of period `< n`. -/
public theorem infiniteReturns_frontier_passage_mesh_gap_null
    {B ε : ℝ} (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
        ∃ a : ℂ, dist c a = proximity c n ∧ (∃ i ≤ n, critical i a = 0) ∧
          ∃ r : ℝ, ε * proximity c n ≤ r ∧ r ≤ proximity c n ∧
            ∀ x : ℂ, (∃ i < n, critical i x = 0) →
              ε * proximity c n / 2 ≤ |dist x a - r|} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.2.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hexc : c ∈ exceptional := frontier_subset hc.1
  have hcl : c ∈ closure centers := boundary_centers hc.1
  obtain ⟨n, ⟨hSh, a, hdist, ha, r, hrlo, hrhi, hgap⟩, hMesh⟩ :=
    (hc.2.2.and_eventually (Passage.short_mesh hexc hna hcl hB hε0 hε1)).exists
  obtain ⟨x, hx, hlt⟩ := hMesh hSh a hdist ha r hrlo hrhi
  exact hlt.not_ge (hgap x hx)

/-- Zero-area criterion from `RescaleCrowdWindow.multiples`: `Shielded` proximity-drop
scales that fail `Crowd.Many c n N L`. -/
public theorem infiniteReturns_shielded_proximity_drop_not_many_null
    {B δ : ℝ} {N k : ℕ} (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 0 < k) :
    ∃ L : ℝ, 1 ≤ L ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
          (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) ∧
          ¬Rescaling.Span.Crowd.Many c n N L} = 0 := by
  obtain ⟨L, hL, hMany⟩ := Rescaling.Span.Crowd.multiples N hk hB hδ
  refine ⟨L, hL, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hSh, hDrop, hNot⟩, hM⟩ :=
    (hc.2.and_eventually (hMany hc.1.exceptional_mem hna)).exists
  exact hNot (hM hSh hDrop)

/-- Zero-area criterion from `LocalCubic.gains`: `Shielded` proximity-drop scales without
a sublinear `j` carrying `‖critical j c‖ ≤ C * ‖critical n c‖`, `ε ≤ ‖dyn c (j + 1)‖`,
and `LocalCubic.Tail c n j m T I`. -/
public theorem infiniteReturns_shielded_proximity_drop_no_local_cubic_tail_null
    {B δ : ℝ} {m q k : ℕ} (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 0 < k) :
    ∃ C T ε : ℝ, 1 ≤ C ∧ 1 ≤ T ∧ 0 < ε ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
          (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) ∧
          ¬∃ j < n, q * (m * (j + 1)) ≤ n ∧ ‖critical j c‖ ≤ C * ‖critical n c‖ ∧
            ε ≤ ‖dyn c (j + 1)‖ ∧ ∃ I, LocalCubic.Tail c n j m T I} = 0 := by
  obtain ⟨C, T, ε, hC, hT, hε, hGains⟩ := LocalCubic.gains m q hB hδ hk
  refine ⟨C, T, ε, hC, hT, hε, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hSh, hDrop, hNot⟩, hG⟩ :=
    (hc.2.and_eventually (hGains hc.1.exceptional_mem.2 hna)).exists
  exact hNot (hG hSh hDrop)

/-- Zero-area criterion from `RescaleCrowdWindow.stable`: `Shielded` scales with
`¬Crowd.Many c n N L` and a forward proximity drop
`(1 + δ) * proximity c (n + k * (n + 1)) ≤ proximity c n`. -/
public theorem infiniteReturns_shielded_not_many_forward_proximity_drop_null
    {B δ : ℝ} {N k : ℕ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
          ¬Rescaling.Span.Crowd.Many c n N L ∧
          (1 + δ) * proximity c (n + k * (n + 1)) ≤ proximity c n} = 0 := by
  obtain ⟨L, hL, hStab⟩ := Rescaling.Span.Crowd.stable N k hB hδ
  refine ⟨L, hL, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hSh, hNotMany, hDrop⟩, hS⟩ :=
    (hc.2.and_eventually (hStab hc.1.exceptional_mem.2 hna)).exists
  exact hDrop.not_gt (hS hSh hNotMany)

end
end MandelbrotArea.Periods
