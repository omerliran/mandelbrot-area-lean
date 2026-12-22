module

public import MandelbrotArea.QuadTransferFlatContactMotionBridge
public import MandelbrotArea.SurgeryEarlySplitFar
public import MandelbrotArea.RescaleBranchRadius
public import MandelbrotArea.RescalePowerExclude
public import MandelbrotArea.RescalePowerWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Surgery EarlySplit, Protected Witness Upgrades, and Frontier Model Bridges (Pass 24)

This module bridges two active frontier lines toward
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` (importing only prebuilt `.olean`s):

1. **Branch (b) `ContactsAtScale.Hit` / `Surgery.EarlySplit.Witness` → `Protected` + `Lift`
   + `Record.Controlled` + `‖dyn c (j + 1)‖ ≤ K * δ`:**
   - `wide_hit_protected`: every wide encounter `Hit c n m ((1 + ε) * ‖critical n c‖) g v` is
     unconditionally `Protected c n m ((1 + ε) * ‖critical n c‖) (ε / (1 + ε)) g`.
   - `witness_protected`: every `Surgery.EarlySplit.Witness c n j i T δ γ` yields a radius
     `R ∈ [δ * ‖critical n c‖, 2 * δ * ‖critical n c‖]` and chart `g` with
     `Protected c n j R γ g`.
   - `shielded_small_dyn_sublinear_protected_witness_and_cap`: at `Shielded c n B` with small
     `‖dyn c (n + 1)‖ ≤ θ`, unconditionally forces a sublinear `j < n / q` carrying
     `Surgery.EarlySplit.Witness c n j i T δ γ`, `Protected c n j R γ g`, the reflected lower
     bound `‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖`, the derivative cap
     `‖dyn c (j + 1)‖ ≤ K_cap * δ`, AND the full `Protected` package (cubic lower bound,
     `Lift`, `Power.Record.Controlled`, and uniform `Site` count cap).
   - `shielded_small_dyn_sublinear_matched_local`: at `Shielded c n B` with small
     `‖dyn c (n + 1)‖ ≤ θ`, forces sublinear `j < n / q` with `Sweep.Branches.Local c n j i`
     and cubic lower bound.
   - `shielded_fixed_gain_pair_prefix_and_far_of_not_ample`: on `InfiniteReturns c ∧ ¬Ample c`,
     fixed-gain `Shielded` scales eventually force `Surgery.EarlySplit.Pair`, `Pair.prefix`,
     and `Surgery.EarlySplit.far`.
   - `logarithmic_samples_with_surgery_split_and_pair_dichotomy_of_not_ample`: upgrades Pass 23's
     `logarithmic_samples` dichotomy with `Pair` + `prefix` + `far` on fixed-gain Branch (a)
     and sublinear `Protected` `Witness` + `‖dyn c (j + 1)‖ ≤ K_cap * δ` + `Branches.Local`
     on Branch (b).

2. **Frontier `Contacts.Deep` escape vs flatness (`RescalePowerExclude`, `RescalePowerBarrier`,
   `RescalePowerSampleDisk`, `RescalePowerDisk`, `RescaleBranchRadius`, `RescaleMotionInterior`):**
   - `not_attracting_deep_compact_exterior_critical_floor_of_not_ample`: compactness induction
     over any compact `D ⊆ Mᶜ` yielding a uniform lower bound `d ≤ ‖critical j (model n a)‖`
     across the `(1 + δ)`-shrunk proximity disk.
   - `frontier_deep_model_escape_or_flat_with_barrier_sampling_radius_of_not_ample`: fuses
     Pass 23's `Clear.Core`-free escape-vs-flatness dichotomy on `frontier M` with
     `RescalePowerBarrier.barrier`, `RescalePowerSampleDisk.sampling` (giving a uniform upper
     bound `‖critical j (model n a)‖ ≤ T_s + ε_s`), `RescalePowerDisk.on_inner` +
     `RescaleMotionInterior.interior` (ruling out `closedBall (model n a) (32 * δ_i) ⊆ M` for
     all `a ∉ interior M` in the shrunk proximity disk), and `RescaleBranchRadius.radius`
     (pinning `proximity c n` by `Ramified.reach c z (n + 1)`).

3. **Four new planar zero-area criteria:**
   - `infiniteReturns_shielded_fixed_gain_no_pair_null`
   - `infiniteReturns_shielded_fixed_gain_not_far_null`
   - `infiniteReturns_deep_barrier_center_hit_null`
   - `infiniteReturns_deep_sample_disk_violation_null`
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Surgery.WideFlat
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Motion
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
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact

/-! ### 1. Upgrading `ContactsAtScale.Hit` / `EarlySplit.Witness` to `Protected` + `Lift` + `Cap` -/

/-- Every wide encounter `ContactsAtScale.Hit c n m ((1 + ε) * ‖critical n c‖) g v` with
`0 < ε` is unconditionally `Protected` at margin `δ = ε / (1 + ε)`. -/
public lemma wide_hit_protected
    {c v : ℂ} {n m : ℕ} {ε : ℝ} {g : ℂ → ℂ} (hε : 0 < ε)
    (hhit : ContactsAtScale.Hit c n m ((1 + ε) * ‖critical n c‖) g v) :
    Power.Contact.Protected c n m ((1 + ε) * ‖critical n c‖) (ε / (1 + ε)) g := by
  refine ⟨hhit.prior.le, hhit.chart, hhit.base, Or.inr ?_⟩
  have h1 : (1 : ℝ) - ε / (1 + ε) = 1 / (1 + ε) := by
    field_simp
    ring
  rw [h1, one_div_mul_eq_div, mul_div_cancel_left₀ _ (by positivity : (1 + ε) ≠ 0)]

/-- Every `Surgery.EarlySplit.Witness c n j i T δ γ` yields a radius
`R ∈ [δ * ‖critical n c‖, 2 * δ * ‖critical n c‖]` and pullback chart `g` that is
`Protected c n j R γ g`. -/
public lemma witness_protected
    {c : ℂ} {n j i : ℕ} {T δ γ : ℝ}
    (hw : Surgery.EarlySplit.Witness c n j i T δ γ) :
    ∃ R : ℝ, ∃ g : ℂ → ℂ,
      δ * ‖critical n c‖ ≤ R ∧ R ≤ 2 * δ * ‖critical n c‖ ∧
      Power.Contact.Protected c n j R γ g := by
  obtain ⟨R, g, v, hhit, hγ, hRlo, hRhi⟩ := hw.landing
  exact ⟨R, g, hRlo, hRhi, hhit.prior.le, hhit.chart, hhit.base, Or.inl ⟨v, hhit, hγ⟩⟩

/-- Helper: for `0 < q`, `n + 1 ≤ q * (n / q + 1)`. -/
private lemma nat_succ_le_mul_div_succ_nat {n q : ℕ} (hq : 0 < q) :
    n + 1 ≤ q * (n / q + 1) := by
  have hmod := Nat.mod_lt n hq
  have hdiv := Nat.div_add_mod n q
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Helper: for `0 < q`, `((n : ℝ) + 1) ≤ (q : ℝ) * (((n / q : ℕ) : ℝ) + 1)`. -/
private lemma nat_succ_le_mul_div_succ {n q : ℕ} (hq : 0 < q) :
    ((n : ℝ) + 1) ≤ (q : ℝ) * (((n / q : ℕ) : ℝ) + 1) := by
  exact_mod_cast nat_succ_le_mul_div_succ_nat (n := n) hq

/-- At every `Shielded c n B` scale with sufficiently small `‖dyn c (n + 1)‖ ≤ θ`,
unconditionally produces a sublinear `j < n / q` carrying:
1. `Surgery.EarlySplit.Witness c n j i T δ γ` (which includes `Sweep.Split`, `‖dyn c (j + 1)‖ ≤ T`,
   and `dist (critical j c) (critical n c) < 2 * δ * ‖critical n c‖`);
2. `Power.Contact.Protected c n j R γ g` at `R ∈ [δ * ‖critical n c‖, 2 * δ * ‖critical n c‖]`;
3. the reflected lower bound `‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖` AND
   the uniform derivative cap `‖dyn c (j + 1)‖ ≤ K_cap * δ`;
4. the full `Protected` package: cubic lower bound, `Lift`, `Power.Record.Controlled`, and
   uniform `Site` count cap. -/
public theorem shielded_small_dyn_sublinear_protected_witness_and_cap
    {B δ : ℝ} {q : ℕ} (hB : 1 ≤ B) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hq : 0 < q) :
    ∃ (T γ θ K_cap θ_c : ℝ) (N_b N_c : ℕ),
      1 ≤ T ∧ 0 < γ ∧ 0 < θ ∧ 1 ≤ K_cap ∧ 0 < θ_c ∧
      ∀ {c : ℂ} {n : ℕ},
        InfiniteReturns c → Shielded c n B → ‖dyn c (n + 1)‖ ≤ θ →
        ∃ j < n / q, ∃ (i : ℕ) (R : ℝ) (g : ℂ → ℂ),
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
            Fintype.card ι ≤ N_c) := by
  obtain ⟨T, γ, θ_s, hT, hγ, hθs, hsplit⟩ := Surgery.EarlySplit.split hB hδ0 hδ
  have hA1 : (1 : ℝ) ≤ 16 * (B * Span.scaleCost) := by
    have hsc : (1 : ℝ) ≤ Span.scaleCost := Span.scale_one
    nlinarith
  obtain ⟨K_cap, hKcap, hcap⟩ := Surgery.EarlySplit.cap hB hA1
  obtain ⟨θ_c, N_b, N_c, hθc, hprot⟩ := protected_contact_cubic_lift_controlled_and_count hγ
  let θ₀ := min θ_s (γ / 8192)
  have hθ0 : 0 < θ₀ := lt_min hθs (by positivity)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let θ := θ₀ / (q : ℝ) ^ 3
  have hθ : 0 < θ := div_pos hθ0 (pow_pos hqpos 3)
  refine ⟨T, γ, θ, K_cap, θ_c, N_b, N_c, hT, hγ, hθ, hKcap, hθc, ?_⟩
  intro c n hs hsh hdyn
  have hdiv_le : n / q ≤ n := Nat.div_le_self n q
  have hsh_m : Shield c (n / q) ‖critical n c‖ B := shielded_implies_shield hsh hdiv_le
  have hq_cube : ((n : ℝ) + 1) ^ 3 ≤ (q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (nat_succ_le_mul_div_succ hq) 3
  have hbound : ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ θ₀ * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
    calc ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖
        ≤ ((q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3) * (θ₀ / (q : ℝ) ^ 3) := by
          gcongr
      _ = θ₀ * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
          field_simp [hqpos.ne']
  have hbound_s : ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ θ_s * (((n / q : ℕ) : ℝ) + 1) ^ 3 :=
    hbound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hbound_g :
      ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ (γ / 8192) * (((n / q : ℕ) : ℝ) + 1) ^ 3 :=
    hbound.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  obtain ⟨j, hj, i, hw⟩ := hsplit hs hsh_m hdiv_le hbound_s
  obtain ⟨R, g, hRlo, hRhi, hp⟩ := witness_protected hw
  have hrefl : ‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖ :=
    Surgery.EarlySplit.reflected hs.exceptional_mem.2 hB hsh_m hw hγ hbound_g
  have hdyn_j : ‖dyn c (j + 1)‖ ≤ K_cap * δ :=
    hcap hs.exceptional_mem.2 hsh_m hj hδ hw hrefl
  have hα0 : (0 : ℝ) < δ / 2 := half_pos hδ0
  have hα1 : 2 * (δ / 2) ≤ 1 := by linarith
  have hαR : 2 * (δ / 2) * ‖critical n c‖ ≤ R := by linarith
  obtain ⟨hcubic, hlift, hcount⟩ := hprot hs hα0 hα1 hαR hp
  exact ⟨j, hj, i, R, g, hRlo, hRhi, hw, hp, hrefl, hdyn_j, hcubic, hlift, hcount⟩

/-- At every `Shielded c n B` scale with sufficiently small `‖dyn c (n + 1)‖ ≤ θ`,
`Surgery.EarlySplit.matched` produces a sublinear `j < n / q` with
`Sweep.Branches.Local c n j i`, the reflected lower bound, and the cubic lower bound. -/
public theorem shielded_small_dyn_sublinear_matched_local
    {B ε : ℝ} {q : ℕ} (hB : 1 ≤ B) (hε : 0 < ε) (hq : 0 < q) :
    ∃ T η θ : ℝ, 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      ∀ {c : ℂ} {n : ℕ},
        InfiniteReturns c → Shielded c n B → ‖dyn c (n + 1)‖ ≤ θ →
        ∃ j < n / q, ∃ i : ℕ,
          θ * ((j : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
          ‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖ ∧
          Sweep.Branches.Local c n j i T η ε := by
  obtain ⟨T, η, θ_m, hT, hη, hθm, hm⟩ := Surgery.EarlySplit.matched hB hε
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let θ := θ_m / (q : ℝ) ^ 3
  have hθ : 0 < θ := div_pos hθm (pow_pos hqpos 3)
  have hθ_le : θ ≤ θ_m := div_le_self hθm.le (one_le_pow₀ hq1)
  refine ⟨T, η, θ, hT, hη, hθ, ?_⟩
  intro c n hs hsh hdyn
  have hdiv_le : n / q ≤ n := Nat.div_le_self n q
  have hsh_m : Shield c (n / q) ‖critical n c‖ B := shielded_implies_shield hsh hdiv_le
  have hq_cube : ((n : ℝ) + 1) ^ 3 ≤ (q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (nat_succ_le_mul_div_succ hq) 3
  have hbound : ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ θ_m * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
    calc ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖
        ≤ ((q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3) * (θ_m / (q : ℝ) ^ 3) := by
          gcongr
      _ = θ_m * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
          field_simp [hqpos.ne']
  obtain ⟨j, hj, i, hcub, hrefl, hloc⟩ := hm hs hsh_m hdiv_le hbound
  have hcub' : θ * ((j : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ_le (by positivity)) hcub
  exact ⟨j, hj, i, hcub', hrefl, hloc⟩

/-- On `InfiniteReturns c ∧ ¬Ample c`, every fixed-gain `Shielded` scale eventually carries
a `Surgery.EarlySplit.Pair c n i j k T η ε` with `j < n / q`, a prefix return
`h < j` with `‖critical h c‖ ≤ 32 * ‖critical n c‖`, and the uniform complementary lower
bound `‖critical n c‖ ≤ C * ‖critical (n - ℓ - 1) c‖` for all `j ≤ ℓ ≤ n / q` with `ℓ < n`. -/
public theorem shielded_fixed_gain_pair_prefix_and_far_of_not_ample
    {B ε δ : ℝ} (hB : 1 ≤ B) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4096) (hδ : 0 < δ) :
    ∃ T η C : ℝ, 1 ≤ T ∧ 0 < η ∧ 1 ≤ C ∧
      ∀ {c : ℂ} {A : ℝ} {q : ℕ},
        InfiniteReturns c → ¬Ample c → 0 < A → 0 < q →
        ∀ᶠ n : ℕ in atTop,
          ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n → Shielded c n B →
          ∃ (i : ℕ), ∃ j < n / q, ∃ k : ℕ,
            Surgery.EarlySplit.Pair c n i j k T η ε ∧
            (∃ h < j, ‖critical h c‖ ≤ 32 * ‖critical n c‖) ∧
            (∀ ℓ : ℕ, j ≤ ℓ → ℓ ≤ n / q → ℓ < n →
              ‖critical n c‖ ≤ C * ‖critical (n - ℓ - 1) c‖) := by
  obtain ⟨T, η, hT, hη, hpair⟩ := Surgery.EarlySplit.pair hB hε0
  obtain ⟨C, hC, hfar⟩ := Surgery.EarlySplit.far hδ hB
  refine ⟨T, η, C, hT, hη, hC, ?_⟩
  intro c A q hs hna hA hq
  filter_upwards [hpair hs hna hδ hA hq] with n hn hdyn hgain hsh
  have hdiv_le : n / q ≤ n := Nat.div_le_self n q
  have hsh_m : Shield c (n / q) ‖critical n c‖ B := shielded_implies_shield hsh hdiv_le
  have hqn : n + 1 ≤ q * (n / q + 1) := nat_succ_le_mul_div_succ_nat hq
  obtain ⟨i, j, hj, k, hp⟩ := hn hdyn hgain (n / q) hqn hsh_m
  exact ⟨i, j, hj, k, hp, hp.prefix hs.exceptional_mem.2 hε,
    hfar hs.exceptional_mem.2 hgain hsh_m hp hε⟩

/-- Upgraded Pass 24 `logarithmic_samples` dichotomy on `InfiniteReturns c ∧ ¬Ample c`:
adds `Surgery.EarlySplit.Pair` + `Pair.prefix` + `Surgery.EarlySplit.far` to fixed-gain
Branch (a), AND adds the sublinear `Protected` `Witness` + `Lift` + `Record.Controlled` +
`Site` count cap + `‖dyn c (j + 1)‖ ≤ K_cap * δ_s` AND sublinear `Sweep.Branches.Local`
to Branch (b). -/
public theorem logarithmic_samples_with_surgery_split_and_pair_dichotomy_of_not_ample
    {δ ε δ_sp ε_g α δ_c ε_t T_p δ_p δ_h ε_w δ_s ε_s : ℝ} {q₀ q₁ q_h q_s : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hqh : 0 < q_h) (hqs : 0 < q_s)
    (hδsp : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1)
    (hεg : 0 < ε_g) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hδc : 0 < δ_c) (hδc_le : 4 * δ_c ≤ α / 100000000 / 32)
    (hεt : 0 < ε_t) (hδp0 : 0 < δ_p) (hδp1 : δ_p ≤ 1)
    (hδh : 0 < δ_h) (hεw : 0 < ε_w)
    (hδs0 : 0 < δ_s) (hδs : δ_s ≤ 1 / 4)
    (hεs0 : 0 < ε_s) (hεs : ε_s ≤ 1 / 4096) :
    ∃ (A B T η θ T_s γ_s K_cap θ_c T_m η_m T_pr η_pr C_far : ℝ) (N_b N_c : ℕ),
      1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      1 ≤ T_s ∧ 0 < γ_s ∧ 1 ≤ K_cap ∧ 0 < θ_c ∧
      1 ≤ T_m ∧ 0 < η_m ∧ 1 ≤ T_pr ∧ 0 < η_pr ∧ 1 ≤ C_far ∧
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
                Renorm.Visits.LocalCubic.Target.Repeat c n q₀ ε_t) ∧
              ∃ (i : ℕ), ∃ j < n / q_s, ∃ k : ℕ,
                Surgery.EarlySplit.Pair c n i j k T_pr η_pr ε_s ∧
                (∃ h < j, ‖critical h c‖ ≤ 32 * ‖critical n c‖) ∧
                (∀ ℓ : ℕ, j ≤ ℓ → ℓ ≤ n / q_s → ℓ < n →
                  ‖critical n c‖ ≤ C_far * ‖critical (n - ℓ - 1) c‖))) ∨
           (‖dyn c (n + 1)‖ ≤ θ ∧
            Paths c n q₀ T_p δ_p ∧
            Spans c n q₁ δ_sp ∧
            (∃ j < n / q_h, ∃ g v, ContactsAtScale.Hit c n j (δ_h * ‖critical n c‖) g v) ∧
            (∃ m < n, θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
              ∃ g v, ContactsAtScale.Hit c n m ((1 + ε_w) * ‖critical n c‖) g v) ∧
            (∃ j < n / q_s, ∃ (i : ℕ) (R : ℝ) (g : ℂ → ℂ),
              δ_s * ‖critical n c‖ ≤ R ∧ R ≤ 2 * δ_s * ‖critical n c‖ ∧
              Surgery.EarlySplit.Witness c n j i T_s δ_s γ_s ∧
              Power.Contact.Protected c n j R γ_s g ∧
              ‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖ ∧
              ‖dyn c (j + 1)‖ ≤ K_cap * δ_s ∧
              (θ_c * (δ_s / 2) * ((j : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖) ∧
              (∃ G : ℂ → ℂ, Power.Contact.Lift c n j g G ((δ_s / 2) * ‖critical n c‖ ^ 2) ∧
                ∀ {x : ℂ} {k l : ℕ} {L K_r T_r ρ : ℝ},
                  Power.Record c x G k (j + 1) l L ((δ_s / 2) * ‖critical n c‖ ^ 2) K_r T_r ρ →
                  Power.Record.Controlled c G (j + 1) l K_r L N_b) ∧
              (∀ {l : ℕ} {ι : Type} [Fintype ι] {t : ι → ℕ},
                Injective t →
                (∀ u, l ≤ t u ∧ t u - l ≤ j ∧ Power.Contact.Site c g j (t u) ∧
                  ‖dyn c (t u)‖ ≤ 64 * ‖dyn c l‖ ∧ ‖dyn c l‖ ≤ 64 * ‖dyn c (t u)‖) →
                Fintype.card ι ≤ N_c)) ∧
            (∃ j < n / q_s, ∃ i : ℕ,
              θ * ((j : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
              ‖critical n c‖ ≤ 16 * (B * Span.scaleCost) * ‖critical i c‖ ∧
              Sweep.Branches.Local c n j i T_m η_m ε_s) ∧
            ∃ m i : ℕ, q₀ * (m + 1) < n + 1 ∧
              Branches.Local c n m i T η ε ∧
              Spans c m q₁ δ_sp ∧
              η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n)) := by
  obtain ⟨A, B, T, η, θ₁, hA, hB, hT, hη, hθ₁, hbase⟩ :=
    logarithmic_samples_with_early_hit_and_encounter_dichotomy_of_not_ample
      (T_p := T_p) hδ hε hq₀ hq₁ hqh hδsp hδsp1 hεg hα0 hα1 hδc hδc_le hεt hδp0 hδp1 hδh hεw
  obtain ⟨T_s, γ_s, θ₂, K_cap, θ_c, N_b, N_c, hTs, hγs, hθ₂, hKcap, hθc, hsurg⟩ :=
    shielded_small_dyn_sublinear_protected_witness_and_cap hB hδs0 hδs hqs
  obtain ⟨T_m, η_m, θ₃, hTm, hηm, hθ₃, hmatch⟩ :=
    shielded_small_dyn_sublinear_matched_local hB hεs0 hqs
  obtain ⟨T_pr, η_pr, C_far, hTpr, hηpr, hCfar, hpair⟩ :=
    shielded_fixed_gain_pair_prefix_and_far_of_not_ample hB hεs0 hεs hεg
  let θ := min θ₁ (min θ₂ θ₃)
  have hθ : 0 < θ := lt_min hθ₁ (lt_min hθ₂ hθ₃)
  have hθ_le1 : θ ≤ θ₁ := min_le_left _ _
  have hθ_le2 : θ ≤ θ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hθ_le3 : θ ≤ θ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A, B, T, η, θ, T_s, γ_s, K_cap, θ_c, T_m, η_m, T_pr, η_pr, C_far, N_b, N_c,
    hA, hB, hT, hη, hθ, hTs, hγs, hKcap, hθc, hTm, hηm, hTpr, hηpr, hCfar, ?_⟩
  intro c hinf hna K r hK hr
  have hA0 : 0 < A := one_pos.trans_le hA
  have hpaths_ev := gain_paths hinf.exceptional_mem hna hεg hA0 hq₀ hδp0 hδp1 T_p
  have harc_ev := Power.Arc.gain hinf.exceptional_mem hna hεg hA0 hq₀ hα0 hα1 hδc hδc_le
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
    hinf.exceptional_mem hna hεg hA0 hq₀ hBt hαt0 hαt_half hαt_scale
  have hpair_ev := hpair hinf hna hA0 hqs
  have hall_ev := hpaths_ev.and (harc_ev.and (halt_ev.and hpair_ev))
  refine ((hbase hinf hna K r hK hr).and_eventually hall_ev).mono ?_
  rintro n ⟨⟨hcr, hdynA, hsh, hprox, hbranch⟩, ⟨hpg, hag, halt, hpr⟩⟩
  refine ⟨hcr, hdynA, hsh, hprox, ?_⟩
  by_cases hgt : θ < ‖dyn c (n + 1)‖
  · left
    refine ⟨hgt, hdynA, fun hgain ↦ ⟨hpg hdynA hgain, hag hdynA hgain, ?_, hpr hdynA hgain hsh⟩⟩
    rcases halt hdynA hgain with hinit | ⟨k, hqk, hflat_k⟩
    · exact Or.inl hinit
    · exact Or.inr (hflat_k.repeat_at hinf.exceptional_mem.2 hqk hBt hαt_le_eps hBt_eps)
  · right
    have hsmall : ‖dyn c (n + 1)‖ ≤ θ := not_lt.mp hgt
    have hsmall1 : ‖dyn c (n + 1)‖ ≤ θ₁ := hsmall.trans hθ_le1
    have hsmall2 : ‖dyn c (n + 1)‖ ≤ θ₂ := hsmall.trans hθ_le2
    have hsmall3 : ‖dyn c (n + 1)‖ ≤ θ₃ := hsmall.trans hθ_le3
    rcases hbranch with ⟨hgt₁, _, _⟩ | ⟨_, hpaths, hspans, hearly, ⟨m, hm, hcub1, hhitw⟩, hrest⟩
    · exact False.elim (hgt₁.not_ge hsmall1)
    · have hcub_w : θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ_le1 (by positivity)) hcub1
      have hsurg_n := hsurg hinf hsh hsmall2
      obtain ⟨jm, hjm, im, hcub3, hrefl3, hloc3⟩ := hmatch hinf hsh hsmall3
      have hcub_m : θ * ((jm : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hθ_le3 (by positivity)) hcub3
      exact ⟨hsmall, hpaths, hspans, hearly, ⟨m, hm, hcub_w, hhitw⟩, hsurg_n,
        ⟨jm, hjm, im, hcub_m, hrefl3, hloc3⟩, hrest⟩

/-! ### 2. Frontier `Contacts.Deep` escape vs flatness with barrier, sampling, and reach pinning -/

/-- Compactness induction over any compact `D ⊆ Mᶜ` using `RescalePowerExclude.exclude`:
for any `j : ℕ`, `1 ≤ A`, `0 < δ`, there exist `B ≥ 1` and `d > 0` such that on
`c ∉ attracting ∧ ¬Ample c`, eventually whenever `Contacts.Deep c n B`, `‖dyn c (n + 1)‖ ≤ A`,
and `model n c ∈ D`, `d ≤ ‖critical j (model n a)‖` holds across the `(1 + δ)`-shrunk
proximity disk. -/
public theorem not_attracting_deep_compact_exterior_critical_floor_of_not_ample
    {D : Set ℂ} {j : ℕ} {A δ : ℝ} (hD : IsCompact D) (hsub : D ⊆ (MandelbrotArea.M)ᶜ)
    (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B d : ℝ, 1 ≤ B ∧ 0 < d ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A → model n c ∈ D →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → d ≤ ‖critical j (model n a)‖ := by
  let P : Set ℂ → Prop := fun K =>
    ∃ B d : ℝ, 1 ≤ B ∧ 0 < d ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A → model n c ∈ K →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → d ≤ ‖critical j (model n a)‖
  change P D
  refine hD.induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨1, 1, le_rfl, one_pos, fun _ _ => Eventually.of_forall fun _ _ _ h => h.elim⟩
  · rintro S T hST ⟨B, d, hB, hd, hT⟩
    exact ⟨B, d, hB, hd, fun hc hna => (hT hc hna).mono fun n hn h1 h2 hS => hn h1 h2 (hST hS)⟩
  · rintro S T ⟨B₁, d₁, hB₁, hd₁, hS⟩ ⟨B₂, d₂, hB₂, hd₂, hT⟩
    refine ⟨max B₁ B₂, min d₁ d₂, le_max_of_le_left hB₁, lt_min hd₁ hd₂, fun hc hna => ?_⟩
    filter_upwards [hS hc hna, hT hc hna] with n hn₁ hn₂ hdeep hdyn hmem a ha
    rcases hmem with h1 | h2
    · exact (min_le_left _ _).trans (hn₁ (Powers.weaker hdeep (le_max_left _ _)) hdyn h1 a ha)
    · exact (min_le_right _ _).trans (hn₂ (Powers.weaker hdeep (le_max_right _ _)) hdyn h2 a ha)
  · intro y hy
    have hyM : y ∉ MandelbrotArea.M := hsub hy
    have hya : y ∉ attracting := fun ha => hyM (all_subset ha)
    have hne : critical j y ≠ 0 := LocalSize.no_zero hya j
    obtain ⟨B, r, d, hB, hr, hd, hexcl⟩ := Powers.exclude (j := j) hA hδ hne
    refine ⟨ball y r, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hr), B, d, hB, hd, ?_⟩
    intro c hc hna
    filter_upwards [hexcl hc hna] with n hn hdeep hdyn hmem
    exact hn hdeep hdyn (Metric.mem_ball.mp hmem)

/-- Fused `Clear.Core`-free frontier `Contacts.Deep` dichotomy on `frontier M` (Pass 24):
combines Pass 23's escape-vs-flatness dichotomy with `RescalePowerBarrier.barrier`,
`RescalePowerSampleDisk.sampling`, `RescalePowerDisk.on_inner` + `RescaleMotionInterior.interior`,
and `RescaleBranchRadius.radius`. -/
public theorem frontier_deep_model_escape_or_flat_with_barrier_sampling_radius_of_not_ample
    {A δ ε δ_i ε_s : ℝ} {k j : ℕ}
    (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) (hδi0 : 0 < δ_i) (hδi1 : δ_i < 1) (hεs : 0 < ε_s) :
    ∃ B T_s L : ℝ, 1 ≤ B ∧ 1 ≤ T_s ∧ 1 ≤ L ∧
      ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          (∀ (a : ℂ) (i : ℕ), i < k * (n + 1) → critical i a = 0 →
            proximity c n < (1 + δ) * dist a c) ∧
          (∀ a ∈ ball c (proximity c n / (1 + δ)),
            sample n j a ≠ 0 ∧ ‖sample n j a‖ ≤ T_s ∧
            ‖sample n j a - critical j (model n a)‖ ≤ ε_s ∧
            ‖critical j (model n a)‖ ≤ T_s + ε_s) ∧
          (∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n →
            critical n a ≠ 0 ∧ ‖dyn a (n + 1)‖ ≤ L ∧
            (a ∉ _root_.interior MandelbrotArea.M →
              ¬(closedBall (model n a) (32 * δ_i) ⊆ MandelbrotArea.M))) ∧
          (∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100 * ‖critical n c‖ ∧ (quad c)^[n + 1] z = 0 ∧
            proximity c n ≤ Ramified.reach c z (n + 1) ∧
            Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n) ∧
          ((model n c ∉ MandelbrotArea.M ∧ 1 / 1024 < ‖model n c‖ ∧ ‖model n c‖ ≤ A ∧
              ‖critical j (model n c)‖ ≤ T_s + ε_s) ∨
           ((1 / 1024 < ‖model n c‖ ∧ ‖model n c‖ ≤ A) ∧
              ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n →
                dist (model n a) (model n c) < ε)) := by
  obtain ⟨B₁, hB₁, hdich⟩ := frontier_deep_model_escape_or_flat_dichotomy_of_not_ample hA hδ hε
  obtain ⟨B₂, hB₂, hbar⟩ := Powers.barrier k hA hδ
  obtain ⟨T_s, hTs, hsamp_all⟩ := Powers.sampling j hA hδ
  obtain ⟨B₃, hB₃, hsamp⟩ := hsamp_all ε_s hεs
  obtain ⟨B_int, hBint, hint⟩ := Motion.interior hδi0 hδi1
  obtain ⟨L, hL, hon_all⟩ := Powers.on_inner hA hδ
  obtain ⟨B₄, hB₄, hon⟩ := hon_all B_int hBint
  obtain ⟨B₅, hB₅, hrad⟩ := Branch.radius hA hδ
  let B := max (max (max B₁ B₂) (max B₃ B₄)) (max B₅ 1000)
  have hB : 1 ≤ B :=
    le_trans hB₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hB_1 : B₁ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB_2 : B₂ ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB_3 : B₃ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hB_4 : B₄ ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hB_5 : B₅ ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_1000 : (1000 : ℝ) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨B, T_s, L, hB, hTs, hL, ?_⟩
  intro c hcf hna
  have hca : c ∉ attracting := (frontier_subset hcf).2
  filter_upwards [hdich hcf hna, hbar hca hna, hsamp hca hna] with n h1 h2 h3 hdeep hdyn
  have h1' := h1 (Powers.weaker hdeep hB_1) hdyn
  have h2' := h2 (Powers.weaker hdeep hB_2) hdyn
  have h3' := h3 (Powers.weaker hdeep hB_3) hdyn
  have h4' : ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n →
      critical n a ≠ 0 ∧ Contacts.Deep a n B_int ∧ ‖dyn a (n + 1)‖ ≤ L :=
    fun a ha => hon hca (Powers.weaker hdeep hB_4) hdyn ha
  have h5' := hrad hca hdyn (Powers.weaker hdeep hB_5)
  have hfloor : 1 / 1024 < ‖model n c‖ := Motion.floor hca (Powers.weaker hdeep hB_1000)
  have hsize : ‖model n c‖ ≤ A := Powers.model_size hdyn
  have h3'' : ∀ a ∈ ball c (proximity c n / (1 + δ)),
      sample n j a ≠ 0 ∧ ‖sample n j a‖ ≤ T_s ∧
      ‖sample n j a - critical j (model n a)‖ ≤ ε_s ∧
      ‖critical j (model n a)‖ ≤ T_s + ε_s := by
    intro a ha
    obtain ⟨hne, hle, hdiff⟩ := h3' a ha
    have htri : ‖critical j (model n a)‖ ≤ T_s + ε_s := by
      have hsub := norm_sub_norm_le (critical j (model n a)) (sample n j a)
      rw [norm_sub_rev] at hsub
      linarith
    exact ⟨hne, hle, hdiff, htri⟩
  have h4'' : ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n →
      critical n a ≠ 0 ∧ ‖dyn a (n + 1)‖ ≤ L ∧
      (a ∉ _root_.interior MandelbrotArea.M →
        ¬(closedBall (model n a) (32 * δ_i) ⊆ MandelbrotArea.M)) := by
    intro a ha
    obtain ⟨hnea, hdeepa, hdyna⟩ := h4' a ha
    refine ⟨hnea, hdyna, fun hni hball => ?_⟩
    have haa : a ∉ attracting := fun ha_in =>
      hni (interior_maximal all_subset attracting_open ha_in)
    exact hni (hint haa hdeepa hball)
  have hc_in_ball : c ∈ ball c (proximity c n / (1 + δ)) :=
    Metric.mem_ball_self (div_pos (proximity_pos hca n) (by positivity))
  have hcrit_c : ‖critical j (model n c)‖ ≤ T_s + ε_s := (h3'' c hc_in_ball).2.2.2
  refine ⟨h2', h3'', h4'', h5', ?_⟩
  rcases h1' with hnotM | hflat
  · exact Or.inl ⟨hnotM, hfloor, hsize, hcrit_c⟩
  · exact Or.inr hflat

/-! ### 3. Four new planar zero-area criteria -/

/-- Planar zero-area criterion from `Surgery.EarlySplit.pair`: parameters with
`InfiniteReturns c` where `EarlySplit.Pair` fails along infinitely many fixed-gain `Shielded`
scales have zero Lebesgue measure. -/
public theorem infiniteReturns_shielded_fixed_gain_no_pair_null
    {B ε δ A : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4096) (hδ : 0 < δ) (hA : 0 < A) (hq : 0 < q) :
    ∃ T η : ℝ, 1 ≤ T ∧ 0 < η ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop,
          ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧ Shielded c n B ∧
          ∀ (i : ℕ), ∀ j < n / q, ∀ k : ℕ, ¬Surgery.EarlySplit.Pair c n i j k T η ε} = 0 := by
  obtain ⟨T, η, _, hT, hη, _, hpf⟩ :=
    shielded_fixed_gain_pair_prefix_and_far_of_not_ample hB hε0 hε hδ
  refine ⟨T, η, hT, hη, ?_⟩
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hs, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hna
  have hev := hpf hs hna hA hq
  obtain ⟨n, ⟨hdyn, hgain, hsh, hno⟩, hgood⟩ := (hfreq.and_eventually hev).exists
  obtain ⟨i, j, hj, k, hp, _, _⟩ := hgood hdyn hgain hsh
  exact hno i j hj k hp

/-- Planar zero-area criterion from `Surgery.EarlySplit.far`: parameters with
`InfiniteReturns c` where `EarlySplit.far` fails along infinitely many fixed-gain `Shielded`
scales have zero Lebesgue measure. -/
public theorem infiniteReturns_shielded_fixed_gain_not_far_null
    {B ε δ A : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4096) (hδ : 0 < δ) (hA : 0 < A) (hq : 0 < q) :
    ∃ T η C : ℝ, 1 ≤ T ∧ 0 < η ∧ 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop,
          ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧ Shielded c n B ∧
          ∀ (i : ℕ), ∀ j < n / q, ∀ k : ℕ,
            Surgery.EarlySplit.Pair c n i j k T η ε →
            ∃ ℓ : ℕ, j ≤ ℓ ∧ ℓ ≤ n / q ∧ ℓ < n ∧
              C * ‖critical (n - ℓ - 1) c‖ < ‖critical n c‖} = 0 := by
  obtain ⟨T, η, C, hT, hη, hC, hpf⟩ :=
    shielded_fixed_gain_pair_prefix_and_far_of_not_ample hB hε0 hε hδ
  refine ⟨T, η, C, hT, hη, hC, ?_⟩
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hs, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hna
  have hev := hpf hs hna hA hq
  obtain ⟨n, ⟨hdyn, hgain, hsh, hbad⟩, hgood⟩ := (hfreq.and_eventually hev).exists
  obtain ⟨i, j, hj, k, hp, _, hfar⟩ := hgood hdyn hgain hsh
  obtain ⟨ℓ, hjl, hlm, hln, hlt⟩ := hbad i j hj k hp
  exact not_lt_of_ge (hfar ℓ hjl hlm hln) hlt

/-- Planar zero-area criterion from `RescalePowerBarrier.barrier`: parameters with
`InfiniteReturns c` where infinitely many `Contacts.Deep` bounded-`dyn` scales admit a
center `a` of period `< k * (n + 1)` inside `(1 + δ) * dist a c ≤ proximity c n` have
zero Lebesgue measure. -/
public theorem infiniteReturns_deep_barrier_center_hit_null
    {k : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ∃ (a : ℂ) (i : ℕ), i < k * (n + 1) ∧ critical i a = 0 ∧
          (1 + δ) * dist a c ≤ proximity c n} = 0 := by
  obtain ⟨B, hB, hbar⟩ := Powers.barrier k hA hδ
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hs, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hna
  have hev := hbar hs.exceptional_mem.2 hna
  obtain ⟨n, ⟨hdeep, hdyn, a, i, hi, hcrit, hdist⟩, hgood⟩ := ((hfreq B hB).and_eventually hev).exists
  exact not_lt_of_ge hdist (hgood hdeep hdyn a i hi hcrit)

/-- Planar zero-area criterion from `RescalePowerSampleDisk.sampling`: parameters with
`InfiniteReturns c` where uniform `sample n j` approximation / nonvanishing on
`ball c (proximity c n / (1 + δ))` fails along infinitely many `Contacts.Deep` bounded-`dyn`
scales have zero Lebesgue measure. -/
public theorem infiniteReturns_deep_sample_disk_violation_null
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
          Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
          ∃ a ∈ ball c (proximity c n / (1 + δ)),
            sample n j a = 0 ∨ T < ‖sample n j a‖ ∨
            ε < ‖sample n j a - critical j (model n a)‖} = 0 := by
  obtain ⟨T, hT, hsamp_all⟩ := Powers.sampling j hA hδ
  obtain ⟨B, hB, hsamp⟩ := hsamp_all ε hε
  refine ⟨T, hT, ?_⟩
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hs, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hna
  have hev := hsamp hs.exceptional_mem.2 hna
  obtain ⟨n, ⟨hdeep, hdyn, a, ha, hbad⟩, hgood⟩ := ((hfreq B hB).and_eventually hev).exists
  obtain ⟨hne, hle, hdiff⟩ := hgood hdeep hdyn a ha
  rcases hbad with h0 | hgt | hgt
  · exact hne h0
  · exact not_lt_of_ge hle hgt
  · exact not_lt_of_ge hdiff hgt

end

end MandelbrotArea.Periods
