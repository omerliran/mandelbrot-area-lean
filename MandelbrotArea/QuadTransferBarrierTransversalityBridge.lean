module

public import MandelbrotArea.QuadTransferMasterObstructionBridge
public import MandelbrotArea.RescaleBarrierRemainder
public import MandelbrotArea.PostcriticalTransversalityNull
public import MandelbrotArea.NonrecurrentNull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Barrier Minimal-Period Remainder Dichotomy & Master Transversality Fusion (Pass 27)

This module proves an unconditional minimal-period (`Nat.find`) upgrade of
`RescaleBarrierRemainder.remainder` and fuses `NonrecurrentNull`,
`PostcriticalTransversalityNull`, and `SingleBranchTransversalityNull` into
Pass 26's master `↔` obstruction equivalence for `volume {c : ℂ | InfiniteReturns c} = 0`:

1. **Unconditional Minimal-Period Barrier Remainder Dichotomy:**
   - `barrier_minimal_center_remainder_dichotomy`: removes the minimality hypothesis
     from `RescaleBarrierRemainder.remainder` via `Nat.find` over all period-`≤ n`
     centers inside `solid S`.
   - `barrier_remainder_floor_of_no_small_early_atScale`: if no earlier `AtScale c i n C`
     return has `K * ‖dyn c (i + 1)‖ < 1`, then the minimal-period center `a₀ ∈ solid S`
     must satisfy the uniform remainder-time derivative floor `1 ≤ T * ‖dyn a₀ ((n + 1) % (q₀ + 1))‖`.
   - `barrier_center_hit_small_remainder_and_no_early_small_dyn_empty`: the locus
     violating both alternatives is empty (for all `c ∉ attracting`).
2. **Frontier Barrier Exclusion & Zero-Area Criterion:**
   - `frontier_shielded_barrier_loop_center_free_of_not_ample`: on `c ∈ frontier M ∧ ¬Ample c`,
     every `6 * D`-clear compact preconnected loop `S ⊆ closedBall c (L * D)` at `Shielded c n B`
     is completely center-free through period `n`.
   - `infiniteReturns_frontier_shielded_barrier_center_hit_null`: matching planar zero-area criterion.
3. **Pass 27 Master `↔` Obstruction Equivalence:**
   - `infiniteReturns_null_iff_master_pass27_obstruction`: strengthens Pass 26's
     `infiniteReturns_null_iff_master_pass26_obstruction` with `¬Nonrecurrent c`
     and the negations of `PostcriticalTransversalityNull.infiniteReturns_postcritical_product_null`,
     `PostcriticalTransversalityNull.infiniteReturns_postcritical_value_null`, and
     `SingleBranchTransversalityNull.infiniteReturns_single_branch_transversality_null`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Renorm.Recurrence
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.Passage
open Renorm.Visits.Rescaling.Span.ClusterPath
open Renorm.Visits.Rescaling.Span.Signed
open Renorm.Visits.Rescaling.Span.Barrier
open Renorm.Visits.Rescaling.Growth
open Renorm.Visits.LocalCubic
open Ramified Ramified.Landing Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact

/-! ### 1. Unconditional Minimal-Period Barrier Remainder Dichotomy -/

/-- Unconditional minimal-period upgrade of `RescaleBarrierRemainder.remainder`:
if a compact preconnected `6 * D`-clear loop `S ⊆ closedBall c (L * D)` around
`c ∉ attracting` at `Shielded c n B` encloses ANY center of period `≤ n` in `solid S`,
then there is a minimal-period center `a₀ ∈ solid S` of period `q₀ ≤ n` satisfying either
`1 ≤ T * ‖dyn a₀ ((n + 1) % (q₀ + 1))‖` or an earlier `AtScale c i n C` return with
`K * ‖dyn c (i + 1)‖ < 1`. -/
public theorem barrier_minimal_center_remainder_dichotomy
    {L B : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ T : ℝ, 1 ≤ T ∧
      ∀ {c : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ},
        c ∉ attracting → 0 < D → S ⊆ closedBall c (L * D) → IsPreconnected S →
        IsCompact S → c ∈ S → (∀ y ∈ S, clear y (6 * D) (n + 1)) → Shielded c n B →
        (∃ a ∈ solid S, ∃ q ≤ n, critical q a = 0) →
        ∃ q₀ ≤ n, ∃ a₀ ∈ solid S, critical q₀ a₀ = 0 ∧
          (∀ x ∈ solid S, ∀ j < q₀, critical j x ≠ 0) ∧
          (1 ≤ T * ‖dyn a₀ ((n + 1) % (q₀ + 1))‖ ∨
            ∃ i < q₀, (n + 1) % (q₀ + 1) = i + 1 ∧ AtScale c i n C ∧ K * ‖dyn c (i + 1)‖ < 1) := by
  classical
  obtain ⟨C, hC, hRem⟩ := Barrier.remainder hL hB
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨T, hT, hR⟩ := hRem K hK
  refine ⟨T, hT, fun {c n D S} hna hD hSub hConn hKmp hcS hClr hSh hex ↦ ?_⟩
  have hEx : ∃ q : ℕ, ∃ a ∈ solid S, critical q a = 0 := by
    obtain ⟨a, ha, q, _, hq⟩ := hex
    exact ⟨q, a, ha, hq⟩
  let q₀ := Nat.find hEx
  obtain ⟨a₀, ha₀, hzero⟩ := Nat.find_spec hEx
  have hq₀_le : q₀ ≤ n := by
    obtain ⟨a, ha, q, hqn, hq⟩ := hex
    exact (Nat.find_min' hEx ⟨a, ha, hq⟩).trans hqn
  have hmin : ∀ x ∈ solid S, ∀ j < q₀, critical j x ≠ 0 :=
    fun x hx j hj hzx ↦ Nat.find_min hEx hj ⟨x, hx, hzx⟩
  exact ⟨q₀, hq₀_le, a₀, ha₀, hzero, hmin,
    hR hna hD hSub hConn hKmp hcS hClr hSh ha₀ hq₀_le hzero hmin⟩

/-- If no earlier `AtScale c i n C` return has `K * ‖dyn c (i + 1)‖ < 1`, then the
minimal-period center `a₀ ∈ solid S` forced by `barrier_minimal_center_remainder_dichotomy`
must satisfy the uniform remainder-time derivative floor `1 ≤ T * ‖dyn a₀ ((n + 1) % (q₀ + 1))‖`. -/
public theorem barrier_remainder_floor_of_no_small_early_atScale
    {L B : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ T : ℝ, 1 ≤ T ∧
      ∀ {c : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ},
        c ∉ attracting → 0 < D → S ⊆ closedBall c (L * D) → IsPreconnected S →
        IsCompact S → c ∈ S → (∀ y ∈ S, clear y (6 * D) (n + 1)) → Shielded c n B →
        (∀ i < n, AtScale c i n C → 1 ≤ K * ‖dyn c (i + 1)‖) →
        (∃ a ∈ solid S, ∃ q ≤ n, critical q a = 0) →
        ∃ q₀ ≤ n, ∃ a₀ ∈ solid S, critical q₀ a₀ = 0 ∧
          (∀ x ∈ solid S, ∀ j < q₀, critical j x ≠ 0) ∧
          1 ≤ T * ‖dyn a₀ ((n + 1) % (q₀ + 1))‖ := by
  obtain ⟨C, hC, hDich⟩ := barrier_minimal_center_remainder_dichotomy hL hB
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨T, hT, hD⟩ := hDich K hK
  refine ⟨T, hT, fun {c n D S} hna hDp hSub hConn hKmp hcS hClr hSh hNoSmall hex ↦ ?_⟩
  obtain ⟨q₀, hq₀, a₀, ha₀, hzero, hmin, hcase⟩ :=
    hD hna hDp hSub hConn hKmp hcS hClr hSh hex
  refine ⟨q₀, hq₀, a₀, ha₀, hzero, hmin, ?_⟩
  rcases hcase with hfloor | ⟨i, hiq, _, hAt, hlt⟩
  · exact hfloor
  · exact absurd hlt (not_lt.mpr (hNoSmall i (hiq.trans_le hq₀) hAt))

/-- Unconditional emptiness: no `c ∉ attracting` can simultaneously enclose a period-`≤ n`
center in a `6 * D`-clear loop `S` at `Shielded c n B`, avoid small early `AtScale`
derivatives, and violate the remainder-time derivative floor on its minimal-period center. -/
public theorem barrier_center_hit_small_remainder_and_no_early_small_dyn_empty
    {L B : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ T : ℝ, 1 ≤ T ∧
      {c : ℂ | c ∉ attracting ∧
        ∃ (n : ℕ) (D : ℝ) (S : Set ℂ),
          0 < D ∧ S ⊆ closedBall c (L * D) ∧ IsPreconnected S ∧ IsCompact S ∧ c ∈ S ∧
          (∀ y ∈ S, clear y (6 * D) (n + 1)) ∧ Shielded c n B ∧
          (∀ i < n, AtScale c i n C → 1 ≤ K * ‖dyn c (i + 1)‖) ∧
          (∃ a ∈ solid S, ∃ q ≤ n, critical q a = 0) ∧
          (∀ q₀ ≤ n, ∀ a₀ ∈ solid S, critical q₀ a₀ = 0 →
            (∀ x ∈ solid S, ∀ j < q₀, critical j x ≠ 0) →
            T * ‖dyn a₀ ((n + 1) % (q₀ + 1))‖ < 1)} = ∅ := by
  obtain ⟨C, hC, hFl⟩ := barrier_remainder_floor_of_no_small_early_atScale hL hB
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  obtain ⟨T, hT, hF⟩ := hFl K hK
  refine ⟨T, hT, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro c ⟨hna, n, D, S, hD, hSub, hConn, hKmp, hcS, hClr, hSh, hNoSmall, hex, hViol⟩
  obtain ⟨q₀, hq₀, a₀, ha₀, hzero, hmin, hfloor⟩ :=
    hF hna hD hSub hConn hKmp hcS hClr hSh hNoSmall hex
  exact (hViol q₀ hq₀ a₀ ha₀ hzero hmin).not_ge hfloor

/-! ### 2. Frontier Barrier Exclusion & Zero-Area Criterion -/

/-- On `c ∈ frontier M ∧ ¬Ample c`, every `6 * D`-clear compact preconnected loop
`S ⊆ closedBall c (L * D)` at `Shielded c n B` is completely center-free through period `n`
(killing the center-hit branch of `RescaleBarrierRemainder` on `frontier M`). -/
public theorem frontier_shielded_barrier_loop_center_free_of_not_ample
    {c : ℂ} {B L : ℝ}
    (hfr : c ∈ frontier MandelbrotArea.M) (hna : ¬Ample c)
    (hB : 1 ≤ B) (hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, Shielded c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
        c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y (6 * D) (n + 1)) →
        ∀ x ∈ solid S, ∀ q ≤ n, critical q x ≠ 0 := by
  have hexc : c ∈ exceptional := frontier_subset hfr
  have hcl : c ∈ closure centers := boundary_centers hfr
  filter_upwards [Passage.shorter hexc hna hcl hB hL] with n hSh
  intro hShield D S hD hKmp hConn hcS hSub hClr x hx q hqn
  have hClr' : ∀ y ∈ S, clear y D n := fun y hy z hz j hj ↦
    hClr y hy z (ball_subset_ball (by linarith) hz) j (hj.trans (Nat.lt_succ_self n))
  exact hSh hShield hD hKmp hConn hcS hSub hClr' x hx q hqn

/-- Planar zero-area criterion: frontier `InfiniteReturns` parameters with `Shielded`
scales admitting a `6 * D`-clear compact preconnected loop `S ⊆ closedBall c (L * D)`
enclosing a period-`≤ n` center in `solid S` have measure zero. -/
public theorem infiniteReturns_frontier_shielded_barrier_center_hit_null
    {B L : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) :
    volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
        ∃ (D : ℝ) (S : Set ℂ), 0 < D ∧ IsCompact S ∧ IsPreconnected S ∧
          c ∈ S ∧ S ⊆ closedBall c (L * D) ∧ (∀ y ∈ S, clear y (6 * D) (n + 1)) ∧
          ∃ x ∈ solid S, ∃ q ≤ n, critical q x = 0} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.2.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hSh, D, S, hD, hKmp, hConn, hcS, hSub, hClr, x, hx, q, hqn, hzero⟩, hFree⟩ :=
    (hc.2.2.and_eventually
      (frontier_shielded_barrier_loop_center_free_of_not_ample hc.1 hna hB hL)).exists
  exact hFree hSh hD hKmp hConn hcS hSub hClr x hx q hqn hzero

/-! ### 3. Pass 27 Master `↔` Obstruction Equivalence -/

/-- Master exact equivalence strengthening Pass 26's
`infiniteReturns_null_iff_master_pass26_obstruction` with `¬Nonrecurrent c`
and the negations of `PostcriticalTransversalityNull.infiniteReturns_postcritical_product_null`,
`PostcriticalTransversalityNull.infiniteReturns_postcritical_value_null`, and
`SingleBranchTransversalityNull.infiniteReturns_single_branch_transversality_null`. -/
public theorem infiniteReturns_null_iff_master_pass27_obstruction :
    ∃ (A_sync A_pair B_pair A_res : ℝ),
      0 < A_sync ∧ 0 < A_pair ∧ 1 ≤ B_pair ∧ 1 ≤ A_res ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          ¬Nonrecurrent c ∧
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
                (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)) ∧
          ¬(∃ C₁ K : ℝ, 1 ≤ C₁ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
            ∃ (q : ℕ) (M_d : ℝ),
              0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
              let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
              R ≤ δ ∧
              (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
                ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
              ‖critical q c‖ * M_d ≤ K / 32 ∧
              (∀ w ∈ closedBall c ((2 * C₁ + 1) * R),
                ‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖)) ∧
          ¬(∃ C₀ K : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
            ∃ (q : ℕ) (M_d : ℝ),
              0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
              let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
              R ≤ δ ∧
              (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
                ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
              ‖critical q c‖ * M_d ≤ K / 32 ∧
              (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
                ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R)))} = 0) := by
  obtain ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, hiff⟩ :=
    infiniteReturns_null_iff_master_pass26_obstruction
  refine ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, ?_⟩
  constructor
  · intro h0
    exact measure_mono_null (fun c hc ↦ hc.1) h0
  · intro hmaster
    rw [hiff]
    let S_nr : Set ℂ := {c : ℂ | Nonrecurrent c}
    let S_pp : Set ℂ := {c : ℂ | InfiniteReturns c ∧
      ∃ C₁ K : ℝ, 1 ≤ C₁ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (M_d : ℝ),
          0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
            ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
          ‖critical q c‖ * M_d ≤ K / 32 ∧
          (∀ w ∈ closedBall c ((2 * C₁ + 1) * R),
            ‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖)}
    let S_pv : Set ℂ := {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ K : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (M_d : ℝ),
          0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
            ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
          ‖critical q c‖ * M_d ≤ K / 32 ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))}
    have hnr0 : volume S_nr = 0 := nonrecurrent_null
    have hpp0 : volume S_pp = 0 := infiniteReturns_postcritical_product_null
    have hpv0 : volume S_pv = 0 := infiniteReturns_postcritical_value_null
    have hunion0 : volume (((_ ∪ S_nr) ∪ S_pp) ∪ S_pv) = 0 :=
      measure_union_null (measure_union_null (measure_union_null hmaster hnr0) hpp0) hpv0
    refine measure_mono_null ?_ hunion0
    rintro c ⟨hinf, hcore, hth, hsub, hpot, hsync, hpp, hsb, hres, hgui, hnest, hleap, hng,
      hdeep, hearly, hsp, hrun, hcirc, hrate, htrans⟩
    by_cases hnr : Nonrecurrent c
    · exact Or.inl (Or.inl (Or.inr hnr))
    · by_cases hprod :
        ∃ C₁ K : ℝ, 1 ≤ C₁ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
          ∃ (q : ℕ) (M_d : ℝ),
            0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
            let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
            R ≤ δ ∧
            (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
              ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
            ‖critical q c‖ * M_d ≤ K / 32 ∧
            (∀ w ∈ closedBall c ((2 * C₁ + 1) * R),
              ‖deriv (critical q) w‖ ≤ C₁ * ‖deriv (critical q) c‖)
      · exact Or.inl (Or.inr ⟨hinf, hprod⟩)
      · by_cases hval :
          ∃ C₀ K : ℝ, 1 ≤ C₀ ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
            ∃ (q : ℕ) (M_d : ℝ),
              0 < M_d ∧ deriv (critical q) c ≠ 0 ∧
              let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
              R ≤ δ ∧
              (∀ w ∈ closedBall c R, ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)),
                ‖deriv ((quad w)^[q]) u‖ ≤ M_d) ∧
              ‖critical q c‖ * M_d ≤ K / 32 ∧
              (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
                ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))
        · exact Or.inr ⟨hinf, hval⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hinf, hcore, hnr, hth, hsub, hpot, hsync, hpp, hsb,
            hres, hgui, hnest, hleap, hng, hdeep, hearly, hsp, hrun, hcirc, hrate,
            htrans, hprod, hval⟩))

end
end MandelbrotArea.Periods
