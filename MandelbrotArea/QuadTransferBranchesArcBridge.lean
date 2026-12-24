module

public import MandelbrotArea.QuadTransferRetreatSyncBridge
public import MandelbrotArea.RimReturnGapBranchesMatched
public import MandelbrotArea.RimReturnGapBranchesBounds
public import MandelbrotArea.RimReturnGapPowerArcWide
public import MandelbrotArea.RimReturnGapSweepSingle
public import MandelbrotArea.RimReturnGapTimeUniform
public import MandelbrotArea.RimReturnGapTimeSpacing
public import MandelbrotArea.RimReturnGapTimeScale
public import MandelbrotArea.RescaleRootTime
public import MandelbrotArea.RescaleWeightedWindow
public import MandelbrotArea.RescalePowerWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Branches.Local Prefix Pinning, Cascading Spans, Logarithmic Samples, and Frontier Nullity Criteria

This module bridges the deepest prebuilt frontier leaves of the repository into the
`QuadTransfer` Branch (a)/(b) dichotomy and planar zero-area framework:

1. **`Branches.Local` two-sided prefix pinning & cascading `Spans` on Branch (b)**:
   - Combines `RimReturnGapBranchesMatched.matched` with `RimReturnGapBranchesBounds.floor`/`cap`
     and Pass 18's `split_pinning_of_shielded` to pin `‖critical n c‖ * ‖dyn c m‖` from both
     sides at every `Branches.Local` prefix `m` while also pinning `Weight.energy c n`.
   - Pairs `Branches.matched` with `RimReturnGapPowerArcWide.weak_spans` so that small
     `‖dyn c (n + 1)‖ ≤ θ` at `Shielded c n B` forces `Spans` BOTH at `n` AND at the short
     prefix `m < n / q₀`, upgrading Pass 20's 3-way Branch (b) obstruction to a simultaneous
     4-way cascade (`Crowd.Disks` + `SuffixTube.weak` + `Branches.Local` + cascading `Spans`).
   - Extracts contrapositive Branch (a) forcing from `¬Spans` and from `¬Branches.Local`.

2. **`RescaleRootTime.logarithmic_samples` 2-way dichotomy & `TimeGap` spacing/cardinality split**:
   - Projects `RescaleRootTime.logarithmic_samples` on `InfiniteReturns c ∧ ¬Ample c` onto a
     sharp 2-way dichotomy between two-sided bounded derivative `θ < ‖dyn c (n + 1)‖ ≤ A` and
     the full Branch (b) `Branches.Local` + cascading `Spans` + `Weight.energy` pinning cascade.
   - Fuses `TimeGap.spacing` and `TimeGap.fixed` into a `Local.Scaled`-free dichotomy:
     either `¬Often P c B Early` simultaneously yields `Spaced` AND a uniform `T`-ball
     cardinality cap `¬Many c n m₀ T`, or `Often P c B Early` holds.
   - Packages `TimeGap.scale` into an explicit `ContactsAtScale.Hit` witness for any pair of
     `T`-ball visits with a derivative floor on the earlier visit.

3. **Planar zero-area (`volume = 0`) criteria from unused frontier coverage leaves**:
   - `RimReturnGapPowerArcWide.spans_coverage` (`¬Spans` at bounded-`dyn` fixed-gain scales),
   - `RimReturnGapSweepSingle.coverage` (`¬ContactsAtScale.Single` at shielded proximity-drop scales),
   - `RescaleWeightedWindow.weighted_window_coverage` (windowed gain around `WeightedLow` scales),
   - `RescalePowerWindow.coverage` (`Contacts.Deep` + bounded `dyn` proximity-drop scales).
-/

open Set Filter Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Growth
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc

/-! ### 1. `Branches.Local` two-sided prefix pinning and cascading `Spans` -/

/-- Two-sided prefix pinning for `Branches.Local c n m i T η ε` at a `Shielded c n B` scale:
simultaneously pins `‖critical n c‖ * ‖dyn c m‖` from below (via `Branches.floor`) and above
(via `Branches.cap` + `Extension.base`), preserves `‖dyn c (m + 1)‖ ≤ ε`, and pins
`Weight.energy c n` from below via Pass 18's `split_pinning_of_shielded`. -/
public theorem branches_local_two_sided_prefix_pinning
    {B T η ε : ℝ} (hB : 1 ≤ B) (hT : 0 < T) (hη : 0 < η) (hε : 0 < ε) :
    ∃ α A' : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ A' ∧
      ∀ {c : ℂ} {n m i : ℕ},
        InfiniteReturns c → Shielded c n B →
        Branches.Local c n m i T η ε →
        η ^ 2 / (16 * (1 + ε) ^ 2) ≤ ‖critical n c‖ * ‖dyn c m‖ ∧
        α ^ 2 * (‖critical n c‖ * ‖dyn c m‖) < 64 * ε ∧
        ‖dyn c (m + 1)‖ ≤ ε ∧
        i < n ∧
        η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.term c n i ∧
        ‖dyn c (n + 1)‖ * Weight.term c n i ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := by
  obtain ⟨α, hα, hα1, hbase⟩ := RigidReturn.Extension.base hB
  obtain ⟨A', hA', hsp⟩ := split_pinning_of_shielded hB
  refine ⟨α, A', hα, hα1, hA', fun {c n m i} hinf hsh hL ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  obtain ⟨R, g, v, hhit, hRlo, hRhi, hv⟩ := hL.lift
  have hfl := Branches.floor hna hhit hv
  have hcp := Branches.cap (hbase hna hsh) (le_refl n) hhit
  have hfloor : η ^ 2 / (16 * (1 + ε) ^ 2) ≤ ‖critical n c‖ * ‖dyn c m‖ := by
    have h1 : η ^ 2 * ‖critical n c‖ ≤ η * R := by
      calc η ^ 2 * ‖critical n c‖ = η * (η * ‖critical n c‖) := by ring
        _ ≤ η * R := mul_le_mul_of_nonneg_left hRlo hη.le
    have h2 : ‖critical n c‖ + R ≤ (1 + ε) * ‖critical n c‖ := by linarith
    have h3 : (‖critical n c‖ + R) ^ 2 ≤ ((1 + ε) * ‖critical n c‖) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith : 0 ≤ ‖critical n c‖ + R) h2 2
    have h4 : η ^ 2 * ‖critical n c‖ ≤
        16 * ((1 + ε) * ‖critical n c‖) ^ 2 * ‖dyn c m‖ :=
      (h1.trans hfl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (norm_nonneg _))
    rw [div_le_iff₀ (by positivity : 0 < 16 * (1 + ε) ^ 2)]
    apply le_of_mul_le_mul_right _ hcn
    nlinarith
  have hcap : α ^ 2 * (‖critical n c‖ * ‖dyn c m‖) < 64 * ε := by
    have h1 : (α * ‖critical n c‖) ^ 2 * ‖dyn c m‖ < 64 * (ε * ‖critical n c‖) :=
      hcp.trans_le (mul_le_mul_of_nonneg_left hRhi (by positivity))
    apply lt_of_mul_lt_mul_right _ hcn.le
    nlinarith
  obtain ⟨hi, _, _, _, _, _, _, hlo, hle_e, _⟩ := hsp hna hsh hT hη hL.toSplit
  exact ⟨hfloor, hcap, hL.cap, hi, hlo, hle_e⟩

/-- Small-`dyn` cascading `Branches.Local` + `Spans` at `Shielded` scales:
for any `B ≥ 1`, `ε > 0`, `q₀, q₁ > 0`, `0 < δ ≤ 1`, sufficiently small `‖dyn c (n + 1)‖ ≤ θ`
at a `Shielded c n B` scale on `InfiniteReturns c` forces `Spans c n q₁ δ` at `n`, a short prefix
`m` with `q₀ * (m + 1) < n + 1` carrying `Branches.Local c n m i T η ε` AND `Spans c m q₁ δ`,
and `Weight.energy` pinning `η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem branches_local_and_cascading_spans_of_small_dyn
    {B ε δ : ℝ} {q₀ q₁ : ℕ}
    (hB : 1 ≤ B) (hε : 0 < ε) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ T η θ : ℝ, 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B → ‖dyn c (n + 1)‖ ≤ θ →
        Spans c n q₁ δ ∧
        ∃ m i : ℕ, q₀ * (m + 1) < n + 1 ∧
          Branches.Local c n m i T η ε ∧
          Spans c m q₁ δ ∧
          η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := by
  obtain ⟨η_sp, hη_sp, hweak_sp⟩ := weak_spans hq₁ hδ hδ1
  let ε' : ℝ := min ε η_sp
  have hε' : 0 < ε' := lt_min hε hη_sp
  obtain ⟨T, η, hT, hη, hmatched⟩ := Branches.matched hB hε'
  obtain ⟨θ₁, hθ₁, hloc⟩ := hmatched q₀ hq₀
  obtain ⟨_, _, hsp⟩ := split_pinning_of_shielded hB
  let θ : ℝ := min θ₁ η_sp
  have hθ : 0 < θ := lt_min hθ₁ hη_sp
  refine ⟨T, η, θ, hT, hη, hθ, fun {c n} hinf hsh hdyn ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hsp_n : Spans c n q₁ δ := hweak_sp hna (hdyn.trans (min_le_right _ _))
  obtain ⟨m, i, hqm, hL'⟩ := hloc hinf hsh (hdyn.trans (min_le_left _ _))
  have hsp_m : Spans c m q₁ δ := hweak_sp hna (hL'.cap.trans (min_le_right _ _))
  have hL : Branches.Local c n m i T η ε :=
    { toSplit := hL'.toSplit
      cap := hL'.cap.trans (min_le_left _ _)
      lift := by
        obtain ⟨R, g, v, hhit, hRlo, hRhi, hv⟩ := hL'.lift
        exact ⟨R, g, v, hhit, hRlo,
          hRhi.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)), hv⟩ }
  obtain ⟨_, _, _, _, _, _, _, hlo, hle_e, _⟩ :=
    hsp hna hsh (by linarith : (0 : ℝ) < T) hη hL.toSplit
  exact ⟨hsp_n, m, i, hqm, hL, hsp_m, hlo.trans hle_e⟩

/-! ### 2. Contrapositive Branch (a) forcing & 4-way Branch (b) cascade -/

/-- Absence of `Spans c k q δ` at a `Shielded` + `Local.Scaled` scale forces Branch (a):
`η_sp < ‖dyn c (k + 1)‖`, uniform `C`-ball cardinality cap `S.card ≤ M`, bounded `S`-energy,
and isolation of excess `Weight.energy` to `Sout`. -/
public theorem branch_a_of_not_spans
    {B C A δ : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ η_sp A' : ℝ, ∃ M : ℕ, 0 < η_sp ∧ 1 ≤ A' ∧
      ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
        InfiniteReturns c → Shielded c k B →
        Local.Scaled c (k + 1) A K₁ →
        C ^ 2 + 1 ≤ K₁ * η_sp →
        ¬Spans c k q δ →
        η_sp < ‖dyn c (k + 1)‖ ∧
        ((Finset.range k).filter fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖).card ≤ M ∧
        ∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
          Weight.term c k i ≤ (M : ℝ) * (4 * A ^ 2 * A' / η_sp ^ 2) ∧
        Weight.energy c k =
          (∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
            Weight.term c k i) +
          (∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
            Weight.term c k i) := by
  obtain ⟨η_sp, hη_sp, hweak_sp⟩ := weak_spans hq hδ hδ1
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hη_sp
  refine ⟨η_sp, A', M, hη_sp, hA', fun {c k K₁} hinf hsh hsc hK₁ hnot ↦ ?_⟩
  have hgt : η_sp < ‖dyn c (k + 1)‖ := by
    by_contra hle
    exact hnot (hweak_sp hinf.exceptional_mem.2 (not_lt.mp hle))
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hgt.le hK₁
  exact ⟨hgt, hcard, hsum, hsplit.1⟩

/-- Absence of a `q`-deep `Branches.Local` prefix at a `Shielded` + `Local.Scaled` scale forces
Branch (a) (`θ < ‖dyn c (k + 1)‖`, uniform `C`-ball cap `S.card ≤ M`, bounded `S`-energy, and
`Sout` isolation). -/
public theorem branch_a_of_not_branches_local
    {B C A ε : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    ∃ T η θ A' : ℝ, ∃ M : ℕ, 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧ 1 ≤ A' ∧
      ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
        InfiniteReturns c → Shielded c k B →
        Local.Scaled c (k + 1) A K₁ →
        C ^ 2 + 1 ≤ K₁ * θ →
        (∀ m i : ℕ, q * (m + 1) < k + 1 → ¬Branches.Local c k m i T η ε) →
        θ < ‖dyn c (k + 1)‖ ∧
        ((Finset.range k).filter fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖).card ≤ M ∧
        ∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
          Weight.term c k i ≤ (M : ℝ) * (4 * A ^ 2 * A' / θ ^ 2) ∧
        Weight.energy c k =
          (∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
            Weight.term c k i) +
          (∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
            Weight.term c k i) := by
  obtain ⟨T, η, hT, hη, hmatched⟩ := Branches.matched hB hε
  obtain ⟨θ, hθ, hloc⟩ := hmatched q hq
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hθ
  refine ⟨T, η, θ, A', M, hT, hη, hθ, hA', fun {c k K₁} hinf hsh hsc hK₁ hnot ↦ ?_⟩
  have hgt : θ < ‖dyn c (k + 1)‖ := by
    by_contra hle
    obtain ⟨m, i, hqm, hL⟩ := hloc hinf hsh (not_lt.mp hle)
    exact hnot m i hqm hL
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hgt.le hK₁
  exact ⟨hgt, hcard, hsum, hsplit.1⟩

/-- Upgraded 4-way simultaneous Branch (b) cascade vs Branch (a) at every `Shielded` + `Local.Scaled`
scale: either Branch (a) holds (`δ₀ ≤ ‖dyn c (k + 1)‖`, uniform `C`-ball cap `S.card ≤ M`,
bounded `S`-energy, `Sout` split), OR Branch (b) (`‖dyn c (k + 1)‖ ≤ δ₀`) simultaneously forces:
1. `N` `Crowd.Disks` inside `18 * ‖critical k c‖ ^ 2`;
2. `SuffixTube.weak` on `dist y c = 8 * ‖critical k c‖ ^ 2`;
3. `q₀`-deep `Branches.Local c k m i T η ε` with `Weight.energy` pinning; AND
4. cascading `Spans c k q₁ δ₁ ∧ Spans c m q₁ δ₁` at both `k` and the short prefix `m`. -/
public theorem shielded_local_scaled_branch_a_or_four_way_branch_b_cascade
    {B C A ε_st δ_st ε_br δ_sp : ℝ} {N q₀ q₁ : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A)
    (hεst : 0 < ε_st) (hεst1 : ε_st ≤ 1) (hδst : 0 < δ_st)
    (hεbr : 0 < ε_br) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hδsp : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1) :
    ∃ δ₀ σ T η A' : ℝ, ∃ M : ℕ,
      0 < δ₀ ∧ 0 < σ ∧ 1 ≤ T ∧ 0 < η ∧ 1 ≤ A' ∧
      ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
        InfiniteReturns c → Shielded c k B →
        Local.Scaled c (k + 1) A K₁ →
        C ^ 2 + 1 ≤ K₁ * δ₀ →
        (δ₀ ≤ ‖dyn c (k + 1)‖ ∧
          ((Finset.range k).filter fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖).card ≤ M ∧
          ∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
            Weight.term c k i ≤ (M : ℝ) * (4 * A ^ 2 * A' / δ₀ ^ 2) ∧
          Weight.energy c k =
            (∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
              Weight.term c k i) +
            (∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
              Weight.term c k i)) ∨
        (‖dyn c (k + 1)‖ ≤ δ₀ ∧
          (∃ F : Fin N → ℂ,
            Span.Crowd.Disks c k N (σ * ‖critical k c‖ ^ 2) (18 * ‖critical k c‖ ^ 2) F) ∧
          (∃ y : ℂ, dist y c = 8 * ‖critical k c‖ ^ 2 ∧
            ClusterPath.LinkedRoots c y k B ε_st ∧
            ∀ j ≤ k,
              (∀ i, j ≤ i → i < k → (1 + δ_st) * ‖critical k c‖ ≤ ‖critical i c‖) →
              Span.Retreat.Linked c y k j B ε_st) ∧
          Spans c k q₁ δ_sp ∧
          ∃ m i : ℕ, q₀ * (m + 1) < k + 1 ∧
            Branches.Local c k m i T η ε_br ∧
            Spans c m q₁ δ_sp ∧
            η / T ^ 2 ≤ ‖dyn c (k + 1)‖ * Weight.energy c k) := by
  obtain ⟨σ, K_disks, hσ, hKd, hdisks⟩ := Span.Retreat.low_disks hB N
  obtain ⟨K_weak, hKw, hweak⟩ := Span.SuffixTube.weak hB hεst hεst1 hδst
  obtain ⟨T, η, θ, hT, hη, hθ, hbr⟩ :=
    branches_local_and_cascading_spans_of_small_dyn hB hεbr hq₀ hq₁ hδsp hδsp1
  let δ₀ : ℝ := min (min K_disks K_weak) θ
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hKd hKw) hθ
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hδ₀
  refine ⟨δ₀, σ, T, η, A', M, hδ₀, hσ, hT, hη, hA', fun {c k K₁} hinf hsh hsc hK₁ ↦ ?_⟩
  by_cases hge : δ₀ ≤ ‖dyn c (k + 1)‖
  · left
    obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hge hK₁
    exact ⟨hge, hcard, hsum, hsplit.1⟩
  · right
    have hle : ‖dyn c (k + 1)‖ ≤ δ₀ := le_of_not_ge hge
    have hle_d : ‖dyn c (k + 1)‖ ≤ K_disks :=
      hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hle_w : ‖dyn c (k + 1)‖ ≤ K_weak :=
      hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hle_θ : ‖dyn c (k + 1)‖ ≤ θ := hle.trans (min_le_right _ _)
    obtain ⟨hsp_k, hrest⟩ := hbr hinf hsh hle_θ
    exact ⟨hle, hdisks hinf.exceptional_mem.2 hsh hle_d,
      hweak hinf.exceptional_mem.2 hsh hle_w, hsp_k, hrest⟩

/-! ### 3. `RescaleRootTime.logarithmic_samples` dichotomy & `TimeGap` spacing/cardinality split -/

/-- Unconditional 2-way dichotomy at `RescaleRootTime.logarithmic_samples` scales on
`InfiniteReturns c ∧ ¬Ample c`: produces infinitely many arbitrarily small `Shielded c n B`
scales with `‖dyn c (n + 1)‖ ≤ A` and full logarithmic proximity-flatness window
`4 ^ m * ‖critical n c‖ ≤ K → proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)` where
either `θ < ‖dyn c (n + 1)‖ ≤ A` (two-sided bounded derivative) OR the full Branch (b)
`Branches.Local` + cascading `Spans` + `Weight.energy` pinning cascade holds. -/
public theorem logarithmic_samples_two_way_dichotomy_of_not_ample
    {δ ε δ_sp : ℝ} {q₀ q₁ : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hδsp : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1) :
    ∃ A B T η θ : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ K r : ℝ, 0 < K → 0 < r →
        ∃ᶠ n : ℕ in atTop,
          ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A ∧ Shielded c n B ∧
          (∀ m : ℕ, 4 ^ m * ‖critical n c‖ ≤ K →
            proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)) ∧
          ((θ < ‖dyn c (n + 1)‖ ∧ ‖dyn c (n + 1)‖ ≤ A) ∨
            (‖dyn c (n + 1)‖ ≤ θ ∧ Spans c n q₁ δ_sp ∧
              ∃ m i : ℕ, q₀ * (m + 1) < n + 1 ∧
                Branches.Local c n m i T η ε ∧
                Spans c m q₁ δ_sp ∧
                η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n)) := by
  obtain ⟨A, hA, hlog⟩ := Span.logarithmic_samples
  obtain ⟨B, hB, hsamples⟩ := hlog δ hδ
  obtain ⟨T, η, θ, hT, hη, hθ, hbr⟩ :=
    branches_local_and_cascading_spans_of_small_dyn hB hε hq₀ hq₁ hδsp hδsp1
  refine ⟨A, B, T, η, θ, hA, hB, hT, hη, hθ, fun {c} hinf hamp K r hK hr ↦ ?_⟩
  refine (hsamples c hinf hamp K r hK hr).mono fun n hn ↦ ?_
  obtain ⟨hrn, hdynA, hsh, hflat⟩ := hn
  refine ⟨hrn, hdynA, hsh, hflat, ?_⟩
  by_cases hgt : θ < ‖dyn c (n + 1)‖
  · left
    exact ⟨hgt, hdynA⟩
  · right
    have hle : ‖dyn c (n + 1)‖ ≤ θ := not_lt.mp hgt
    obtain ⟨hsp_n, hrest⟩ := hbr hinf hsh hle
    exact ⟨hle, hsp_n, hrest⟩

/-- `Local.Scaled`-free `TimeGap` spacing and `T`-ball cardinality dichotomy:
for any `c ∉ attracting`, `P : ℕ → Prop`, and `B, T, A ≥ 1`, EITHER:
- `¬TimeGap.Often P c B TimeGap.Early`, in which case `P n ∧ Shielded c n B` eventually forces
  BOTH `TimeGap.Spaced c n m T A` (for some `m > 0`) AND a uniform `T`-ball cardinality cap
  `¬TimeGap.Many c n m₀ T` (for some `m₀`, without requiring `Local.Scaled`); OR
- `TimeGap.Often P c B TimeGap.Early` holds. -/
public theorem time_spacing_or_uniform_early_dichotomy
    {c : ℂ} {P : ℕ → Prop} {B T A : ℝ}
    (hna : c ∉ attracting) (hB : 1 ≤ B) (hT : 1 ≤ T) (hA : 1 ≤ A) :
    (¬TimeGap.Often P c B TimeGap.Early ∧
      (∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, P n → Shielded c n B → TimeGap.Spaced c n m T A) ∧
      (∃ m₀ : ℕ, ∀ᶠ n : ℕ in atTop, P n → Shielded c n B → ¬TimeGap.Many c n m₀ T)) ∨
    TimeGap.Often P c B TimeGap.Early := by
  by_cases hoften : TimeGap.Often P c B TimeGap.Early
  · exact Or.inr hoften
  · left
    refine ⟨hoften, TimeGap.spacing hna hB hT hA hoften, ?_⟩
    by_contra hno
    push Not at hno
    have hmany : ∀ m : ℕ, ∃ᶠ n : ℕ in atTop, P n ∧ Shielded c n B ∧ TimeGap.Many c n m T := by
      intro m
      refine (not_eventually.mp (hno m)).mono fun n hn ↦ ?_
      push Not at hn
      exact hn
    obtain ⟨L, hL, hfixed⟩ := TimeGap.fixed hna hB hT hmany
    exact hoften ⟨L, hL, fun m hm ↦ (hfixed m hm).mono fun n ⟨hp, hsh, _, hearly⟩ ↦
      ⟨hp, hsh, hearly⟩⟩

/-- Direct `TimeGap.scale` hit witness: at any `Shielded c n B` scale, any pair of `T`-ball
visits `i < j ≤ n` with derivative floor `ε ≤ ‖dyn c (i + 1)‖` produces a
`ContactsAtScale.Hit c j h (L * ‖critical n c‖) g v` with `h + 1 ≤ j - i`. -/
public theorem shielded_dyn_floor_pair_hit
    {B T ε : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {c : ℂ} {n i j : ℕ},
      c ∉ attracting → Shielded c n B → i < j → j ≤ n →
      ‖critical i c‖ ≤ T * ‖critical n c‖ → ‖critical j c‖ ≤ T * ‖critical n c‖ →
      ε ≤ ‖dyn c (i + 1)‖ →
      ∃ h : ℕ, h + 1 ≤ j - i ∧ ∃ g v, ContactsAtScale.Hit c j h (L * ‖critical n c‖) g v :=
  TimeGap.scale hB hT hε

/-! ### 4. Planar zero-area (`volume = 0`) criteria from unused frontier coverage leaves -/

/-- Planar zero-area criterion from `RimReturnGapPowerArcWide.spans_coverage`:
parameters with `InfiniteReturns c` that frequently exhibit `‖dyn c (n + 1)‖ ≤ A`,
fixed contact gain `ε ≤ Contacts.gain c n`, and `¬Spans c n q δ` have planar measure zero. -/
public theorem infiniteReturns_not_spans_null
    {ε A δ : ℝ} {q : ℕ}
    (hε : 0 < ε) (hA : 0 < A) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧ ¬Spans c n q δ} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, spans_coverage hc.1.exceptional_mem hε hA hq hδ hδ1 hc.2⟩

/-- Planar zero-area criterion from `RimReturnGapSweepSingle.coverage`:
parameters with `InfiniteReturns c` that for every `T ≥ 1, K > 0` frequently exhibit shielded
proximity-drop scales without `ContactsAtScale.Single c n m T K` have planar measure zero. -/
public theorem infiniteReturns_not_sweep_single_null
    {B δ : ℝ} {m k : ℕ}
    (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 0 < k) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ T : ℝ, 1 ≤ T → ∀ K : ℝ, 0 < K → ∃ᶠ n : ℕ in atTop,
        Shielded c n B ∧
        (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1) ∧
        ¬ContactsAtScale.Single c n m T K} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, RigidReturn.Sweep.coverage hc.1 hB hδ m hk hc.2⟩

/-- Planar zero-area criterion from `RescaleWeightedWindow.weighted_window_coverage`:
parameters with `InfiniteReturns c` that frequently exhibit `WeightedLow c A (n + 1)` with a
fixed gain `δ ≤ gain c i` inside the window `n - m ≤ i ≤ n + k` have planar measure zero. -/
public theorem infiniteReturns_weighted_window_gain_null
    {A δ : ℝ} {m k : ℕ}
    (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        WeightedLow c A (n + 1) ∧
        ∃ i : ℕ, n ≤ i + m ∧ i ≤ n + k ∧ δ ≤ gain c i} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, weighted_window_coverage hc.1 hA hδ m k hc.2⟩

/-- Planar zero-area criterion from `RescalePowerWindow.coverage`:
parameters with `InfiniteReturns c` that for every `B ≥ 1` frequently exhibit `Contacts.Deep c n B`
with `‖dyn c (n + 1)‖ ≤ A` and a `k`-multiple proximity drop have planar measure zero. -/
public theorem infiniteReturns_power_window_deep_null
    {A δ : ℝ} {k : ℕ}
    (hk : 0 < k) (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        (1 + δ) * proximity c (k * (n + 1) - 1) ≤ proximity c (n - 1)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  exact ⟨hc.1, Span.Powers.coverage hc.1.exceptional_mem.2 hk hA hδ hc.2⟩

end

end MandelbrotArea.Periods
