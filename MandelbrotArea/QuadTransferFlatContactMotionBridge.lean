module

public import MandelbrotArea.QuadTransferArcCircuitBridge
public import MandelbrotArea.RimReturnGapPowerFlatEarly
public import MandelbrotArea.RimReturnGapPowerFlatCount
public import MandelbrotArea.RimReturnGapPowerContactBound
public import MandelbrotArea.RimReturnGapPowerContactCount
public import MandelbrotArea.RimReturnGapPowerContactCubic
public import MandelbrotArea.RimReturnGapPowerContactWide
public import MandelbrotArea.RescalePowerFlat
public import MandelbrotArea.RescaleMotionFloor
public import MandelbrotArea.RescaleMotionInterior
public import MandelbrotArea.RescaleMotionExterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PowerFlat, PowerContact, and Clear.Core-Free Frontier Motion Flatness Bridges

This module bridges the prebuilt `PowerFlat` (`Early`, `Inverse`, `Count`), `PowerContact`
(`Cubic`, `Lift`, `Bound`, `Count`, `Wide`), `RescalePowerFlat`, and `RescaleMotion`
(`Floor`, `Interior`, `Exterior`) frontier leaves into the `QuadTransfer` Branch (a)/(b)
dichotomy and planar zero-area framework:

1. **`Shielded` → `PowerFlatEarly`, `PowerFlatInverse`, `PowerFlatCount`, and `PowerContact`:**
   - `shielded_implies_shield`: `Shielded c n B` implies `Shield c m ‖critical n c‖ B` for all
     `m ≤ n`, transferring `Power.Flat.local_floor` directly to `Shielded` scales.
   - `shielded_small_dyn_forces_early_hit` & `shielded_small_dyn_sublinear_hit_and_wide_encounter`:
     `Shielded c n B` kills the precritical-root disjunct of `Power.Flat.root_or_hit`, so
     small `‖dyn c (n + 1)‖` unconditionally forces BOTH a sublinear-depth `ContactsAtScale.Hit`
     (`j < n / q`) at any prescribed radius `δ * ‖critical n c‖` AND a wide `ContactsAtScale.Hit`
     (`m < n`, radius `(1 + ε) * ‖critical n c‖`) with cubic floor
     `θ * ((m : ℝ) + 1)^3 < ((n : ℝ) + 1)^3 * ‖dyn c (n + 1)‖`.
   - `protected_contact_cubic_lift_controlled_and_count`: bundles `Power.Contact.uniform`,
     `Power.Contact.lift`, `Power.Contact.bounded`, and `Power.Contact.count` at any
     `Protected c n m R δ g` witness.
   - `backward_inverse_small_dyn_return_and_record_controlled`: pairs `Power.Flat.terminal`
     with `Power.Flat.controlled`.

2. **Upgraded `logarithmic_samples` dichotomy on `¬Ample c`:**
   - `logarithmic_samples_with_early_hit_and_encounter_dichotomy_of_not_ample`: upgrades Pass 22's
     Branch (b) cascade with both the sublinear `ContactsAtScale.Hit` (`j < n / q_h`) and the
     wide `ContactsAtScale.Hit` (`m < n`) with its cubic time-derivative floor.

3. **`Clear.Core`-free frontier flatness on `model n c ∈ M` (`RescalePowerFlat` + `RescaleMotion`):**
   - `frontier_model_avoids_compact_interior`: uniform `Contacts.Deep` avoidance of any compact
     subset of `interior MandelbrotArea.M` for `c ∈ frontier MandelbrotArea.M`.
   - `frontier_model_in_M_flat_of_not_ample`: via `IsCompact.induction_on` on compact
     `MandelbrotArea.M`, combining `RescalePowerFlat.boundary` on `frontier M` with
     `RescaleMotionInterior.avoids` on `interior M` and `RescaleMotionFloor.floor`, proves that
     at `c ∈ frontier M` with `¬Ample c`, `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧ model n c ∈ M`
     forces `1 / 1024 < ‖model n c‖ ≤ A` and `ε`-flatness of `model n` on the `(1 + δ)`-shrunk
     proximity disk — **without any `Clear.Core` hypothesis**.
   - `frontier_deep_model_escape_or_flat_dichotomy_of_not_ample` &
     `not_attracting_compact_frontier_flat_of_not_ample`: the resulting escape-vs-flatness
     dichotomy on `frontier M` and uniform flatness on compact subsets of `frontier M` for
     arbitrary `c ∉ attracting`.

4. **Three new planar zero-area (`volume = 0`) criteria:**
   - `frontier_infiniteReturns_deep_model_in_M_nonflat_null` (`Clear.Core`-free!),
   - `infiniteReturns_deep_frontier_model_nonflat_null`,
   - `infiniteReturns_deep_closure_centers_nonflat_null`.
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

/-! ### 1. `Shielded` → `PowerFlatEarly`, `PowerFlatInverse`, `PowerFlatCount`, and `PowerContact` -/

/-- `Shielded c n B` immediately implies `Shield c m ‖critical n c‖ B` for every `m ≤ n`. -/
public lemma shielded_implies_shield
    {c : ℂ} {n m : ℕ} {B : ℝ} (hsh : Shielded c n B) (hm : m ≤ n) :
    Shield c m ‖critical n c‖ B := by
  rintro z ⟨i, hi, hz⟩
  exact hsh i (hi.trans hm) z hz

/-- `Power.Flat.local_floor` transferred directly to `Shielded c n B` scales. -/
public theorem shielded_local_floor
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c n B → δ * ‖critical n c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n - m) c) m R →
      θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ := by
  obtain ⟨θ, hθ, hfloor⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.local_floor hB hδ
  refine ⟨θ, hθ, ?_⟩
  intro c n m R hinf hsh hR hm hinv
  exact hfloor hinf (shielded_implies_shield hsh hm) hR hm hinv

/-- `Shielded c n B` kills the precritical-root disjunct of `Power.Flat.root_or_hit`, so
`((n : ℝ) + 1)^3 * ‖dyn c (n + 1)‖ ≤ θ * ((m : ℝ) + 1)^3` unconditionally forces an earlier
`ContactsAtScale.Hit` at depth `j < m` and radius `R ≥ δ * ‖critical n c‖`. -/
public theorem shielded_small_dyn_forces_early_hit
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ},
      InfiniteReturns c → Shielded c n B → δ * ‖critical n c‖ ≤ R → m ≤ n →
      ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ θ * ((m : ℝ) + 1) ^ 3 →
      ∃ j < m, ∃ g v, ContactsAtScale.Hit c n j R g v := by
  obtain ⟨θ, hθ, hrh⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.root_or_hit hB hδ
  refine ⟨θ, hθ, ?_⟩
  intro c n m R hinf hsh hR hm hdyn
  rcases hrh hinf hR hm hdyn with ⟨i, hi, w, hw, hlt⟩ | hhit
  · exact False.elim (hlt.not_ge (hsh i (hi.trans hm) w hw))
  · exact hhit

/-- At any `Shielded c n B` scale with `‖dyn c (n + 1)‖ ≤ θ`, combining
`shielded_small_dyn_forces_early_hit` (at `m = n / q`) with `Power.Contact.encounter` forces
BOTH:
1. a sublinear-depth `ContactsAtScale.Hit` (`j < n / q`) at any prescribed radius
   `δ * ‖critical n c‖`, AND
2. a wide `ContactsAtScale.Hit` (`m < n`) at radius `(1 + ε) * ‖critical n c‖` with the cubic
   time-derivative floor `θ * ((m : ℝ) + 1)^3 < ((n : ℝ) + 1)^3 * ‖dyn c (n + 1)‖`. -/
public theorem shielded_small_dyn_sublinear_hit_and_wide_encounter
    {B δ ε : ℝ} {q : ℕ} (hB : 1 ≤ B) (hδ : 0 < δ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → Shielded c n B → ‖dyn c (n + 1)‖ ≤ θ →
      (∃ j < n / q, ∃ g v, ContactsAtScale.Hit c n j (δ * ‖critical n c‖) g v) ∧
      (∃ m < n, θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
        ∃ g v, ContactsAtScale.Hit c n m ((1 + ε) * ‖critical n c‖) g v) := by
  obtain ⟨θ₁, hθ₁, hearly⟩ := shielded_small_dyn_forces_early_hit hB hδ
  obtain ⟨θ₂, hθ₂, henc⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.encounter hε
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let θ : ℝ := min (θ₁ / (q : ℝ) ^ 3) θ₂
  have hθ : 0 < θ := lt_min (div_pos hθ₁ (pow_pos hqR 3)) hθ₂
  refine ⟨θ, hθ, ?_⟩
  intro c n hinf hsh hdyn
  have hdyn₁ : ‖dyn c (n + 1)‖ ≤ θ₁ / (q : ℝ) ^ 3 := hdyn.trans (min_le_left _ _)
  have hdyn₂ : ‖dyn c (n + 1)‖ ≤ θ₂ := hdyn.trans (min_le_right _ _)
  constructor
  · have hdiv_le : n / q ≤ n := Nat.div_le_self n q
    have hnat : n + 1 ≤ q * (n / q + 1) := by
      have hlt : n < q * (n / q + 1) := by
        calc
          n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
          _ < q * (n / q) + q := Nat.add_lt_add_left (Nat.mod_lt n hq) _
          _ = q * (n / q + 1) := by ring
      omega
    have hcast : (n : ℝ) + 1 ≤ (q : ℝ) * (((n / q : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat
    have hpow : ((n : ℝ) + 1) ^ 3 ≤ (q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
      calc
        ((n : ℝ) + 1) ^ 3 ≤ ((q : ℝ) * (((n / q : ℕ) : ℝ) + 1)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hcast 3
        _ = (q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by ring
    have hbound : ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ θ₁ * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
      calc
        ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖
            ≤ ((q : ℝ) ^ 3 * (((n / q : ℕ) : ℝ) + 1) ^ 3) * (θ₁ / (q : ℝ) ^ 3) :=
          mul_le_mul hpow hdyn₁ (norm_nonneg _) (by positivity)
        _ = θ₁ * (((n / q : ℕ) : ℝ) + 1) ^ 3 := by
          have hq3 : (q : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hqR.ne'
          field_simp [hq3]
    exact hearly hinf hsh le_rfl hdiv_le hbound
  · obtain ⟨m, hm, hcub, g, v, hhit⟩ := henc hinf le_rfl hdyn₂
    refine ⟨m, hm, lt_of_le_of_lt ?_ hcub, g, v, hhit⟩
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

/-- Bundled `Protected` contact consequences: every `Protected c n m R δ g` witness with
`2 * α * ‖critical n c‖ ≤ R` simultaneously gives the uniform cubic derivative floor
(`Power.Contact.uniform`), a lifted chart `G` whose every `Power.Record` is uniformly
`Record.Controlled` (`Power.Contact.lift` + `Power.Contact.bounded`), and a uniform
multiplicity cap on comparable-`dyn` sites (`Power.Contact.count`). -/
public theorem protected_contact_cubic_lift_controlled_and_count
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (θ : ℝ) (N_b N_c : ℕ), 0 < θ ∧
      ∀ {c : ℂ} {n m : ℕ} {α R : ℝ} {g : ℂ → ℂ},
        InfiniteReturns c → 0 < α → 2 * α ≤ 1 → 2 * α * ‖critical n c‖ ≤ R →
        Protected c n m R δ g →
        (θ * α * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖) ∧
        (∃ G : ℂ → ℂ, Lift c n m g G (α * ‖critical n c‖ ^ 2) ∧
          ∀ {x : ℂ} {k l : ℕ} {L K T ρ : ℝ},
            Power.Record c x G k (m + 1) l L (α * ‖critical n c‖ ^ 2) K T ρ →
            Power.Record.Controlled c G (m + 1) l K L N_b) ∧
        (∀ {l : ℕ} {ι : Type} [Fintype ι] {t : ι → ℕ},
          Injective t →
          (∀ i, l ≤ t i ∧ t i - l ≤ m ∧ Site c g m (t i) ∧
            ‖dyn c (t i)‖ ≤ 64 * ‖dyn c l‖ ∧ ‖dyn c l‖ ≤ 64 * ‖dyn c (t i)‖) →
          Fintype.card ι ≤ N_c) := by
  obtain ⟨θ, hθ, hcub⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.uniform hδ
  obtain ⟨N_b, hbd⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.bounded hδ
  obtain ⟨N_c, hcnt⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.count hδ
  refine ⟨θ, N_b, N_c, hθ, ?_⟩
  intro c n m α R g hinf hα0 h2α hR hprot
  have hα1 : α ≤ 1 := by linarith
  have hαR : α * ‖critical n c‖ ≤ R := by
    have : α * ‖critical n c‖ ≤ 2 * α * ‖critical n c‖ := by nlinarith [norm_nonneg (critical n c)]
    exact this.trans hR
  refine ⟨hcub hinf hα0 hα1 hαR hprot, ?_, ?_⟩
  · obtain ⟨G, hG⟩ :=
      Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.lift
        hinf hprot hα0 h2α hR
    exact ⟨G, hG, fun hrec ↦ hbd hprot hG hrec⟩
  · intro l ι _ t hinj ht
    exact hcnt hinf hprot hinj ht

/-- Pairing `Power.Flat.terminal` with `Power.Flat.controlled`: a `Backward.Inverse`
at small `dyn` forces a `Return` witness, while any `Power.Record` avoiding `Return` is
uniformly `Record.Controlled`. -/
public theorem backward_inverse_small_dyn_return_and_record_controlled
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ : ℝ) (N : ℕ), 0 < θ ∧
      (∀ {c : ℂ} {n m : ℕ} {α R : ℝ},
        InfiniteReturns c → 0 < α → α ≤ 1 → 2 * α * ‖critical n c‖ ≤ R → m ≤ n →
        Backward.Inverse c (critical n c) (critical (n - m) c) m R →
        ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ θ * α * ((m : ℝ) + 1) ^ 3 →
        Return c (critical (n + 1) c) (m + 1) (α * ‖critical n c‖ ^ 2 / 4) ε) ∧
      (∀ {c x : ℂ} {k m n : ℕ} {L R K T ρ : ℝ} {g : ℂ → ℂ},
        Power.Record c x g k m n L R K T ρ →
        ¬Return c x m (2 * ρ * L ^ 2) ε →
        Power.Record.Controlled c g m n K L N) := by
  obtain ⟨θ, hθ, hterm⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.terminal hε
  obtain ⟨N, hctrl⟩ :=
    Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.controlled hε
  exact ⟨θ, N, hθ, fun hinf hα0 hα1 hR hm hinv hdyn ↦ hterm hinf hα0 hα1 hR hm hinv hdyn,
    fun hrec hnr ↦ hctrl hrec hnr⟩

/-! ### 2. Upgraded `logarithmic_samples` dichotomy on `¬Ample c` -/

/-- Upgrades Pass 22's `logarithmic_samples_with_paths_and_arc_dichotomy_of_not_ample`: on
Branch (b) (`‖dyn c (n + 1)‖ ≤ θ`), in addition to `Paths`, `Spans`, `Branches.Local`, and the
`Weight.energy` floor, we now unconditionally obtain BOTH a sublinear-depth `ContactsAtScale.Hit`
(`j < n / q_h`, radius `δ_h * ‖critical n c‖`) AND a wide `ContactsAtScale.Hit` (`m < n`, radius
`(1 + ε_w) * ‖critical n c‖`) with cubic floor
`θ * ((m : ℝ) + 1)^3 < ((n : ℝ) + 1)^3 * ‖dyn c (n + 1)‖`. -/
public theorem logarithmic_samples_with_early_hit_and_encounter_dichotomy_of_not_ample
    {δ ε δ_sp ε_g α δ_c ε_t T_p δ_p δ_h ε_w : ℝ} {q₀ q₁ q_h : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hqh : 0 < q_h)
    (hδsp : 0 < δ_sp) (hδsp1 : δ_sp ≤ 1)
    (hεg : 0 < ε_g) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hδc : 0 < δ_c) (hδc_le : 4 * δ_c ≤ α / 100000000 / 32)
    (hεt : 0 < ε_t) (hδp0 : 0 < δ_p) (hδp1 : δ_p ≤ 1)
    (hδh : 0 < δ_h) (hεw : 0 < ε_w) :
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
           (‖dyn c (n + 1)‖ ≤ θ ∧
            Paths c n q₀ T_p δ_p ∧
            Spans c n q₁ δ_sp ∧
            (∃ j < n / q_h, ∃ g v, ContactsAtScale.Hit c n j (δ_h * ‖critical n c‖) g v) ∧
            (∃ m < n, θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
              ∃ g v, ContactsAtScale.Hit c n m ((1 + ε_w) * ‖critical n c‖) g v) ∧
            ∃ m i : ℕ, q₀ * (m + 1) < n + 1 ∧
              Branches.Local c n m i T η ε ∧
              Spans c m q₁ δ_sp ∧
              η / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n)) := by
  obtain ⟨A, B, T, η, θ₁, hA, hB, hT, hη, hθ₁, hbase⟩ :=
    logarithmic_samples_with_paths_and_arc_dichotomy_of_not_ample
      (T_p := T_p) hδ hε hq₀ hq₁ hδsp hδsp1 hεg hα0 hα1 hδc hδc_le hεt hδp0 hδp1
  obtain ⟨θ₂, hθ₂, hhit⟩ :=
    shielded_small_dyn_sublinear_hit_and_wide_encounter hB hδh hεw hqh
  let θ : ℝ := min θ₁ θ₂
  have hθ : 0 < θ := lt_min hθ₁ hθ₂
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
  refine ((hbase hinf hamp K r hK hr).and_eventually hall_ev).mono ?_
  rintro n ⟨⟨hcr, hdynA, hsh, hprox, hbranch⟩, ⟨hpg, hag, halt⟩⟩
  refine ⟨hcr, hdynA, hsh, hprox, ?_⟩
  by_cases hgt : θ < ‖dyn c (n + 1)‖
  · left
    refine ⟨hgt, hdynA, fun hgain ↦ ⟨hpg hdynA hgain, hag hdynA hgain, ?_⟩⟩
    rcases halt hdynA hgain with hinit | ⟨k, hqk, hflat_k⟩
    · exact Or.inl hinit
    · exact Or.inr (hflat_k.repeat_at hinf.exceptional_mem.2 hqk hBt hαt_le_eps hBt_eps)
  · right
    have hsmall : ‖dyn c (n + 1)‖ ≤ θ := not_lt.mp hgt
    have hle₁ : ‖dyn c (n + 1)‖ ≤ θ₁ := hsmall.trans (min_le_left _ _)
    have hle₂ : ‖dyn c (n + 1)‖ ≤ θ₂ := hsmall.trans (min_le_right _ _)
    obtain ⟨hsub, ⟨m, hm, hcub, g, v, hw⟩⟩ := hhit hinf hsh hle₂
    rcases hbranch with ⟨hgt₁, _, _⟩ | ⟨_, hpaths, hspans, hrest⟩
    · exact False.elim (hgt₁.not_ge hle₁)
    · refine ⟨hsmall, hpaths, hspans, hsub, ⟨m, hm, lt_of_le_of_lt ?_ hcub, g, v, hw⟩, hrest⟩
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

/-! ### 3. `Clear.Core`-free frontier flatness on `model n c ∈ M` -/

/-- For every compact subset `D ⊆ interior MandelbrotArea.M`, there is a uniform depth `B ≥ 1`
such that at every `c ∈ frontier MandelbrotArea.M` and `Contacts.Deep c n B`, `model n c ∉ D`. -/
public theorem frontier_model_avoids_compact_interior
    {D : Set ℂ} (hD : IsCompact D) (hsub : D ⊆ _root_.interior MandelbrotArea.M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ frontier MandelbrotArea.M → Contacts.Deep c n B → model n c ∉ D := by
  let P : Set ℂ → Prop := fun E ↦
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ frontier MandelbrotArea.M → Contacts.Deep c n B → model n c ∉ E
  change P D
  refine hD.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, le_rfl, fun _ _ hmem ↦ hmem⟩
  · rintro E₁ E₂ hE ⟨B, hB, h⟩
    exact ⟨B, hB, fun hc hd hmem ↦ h hc hd (hE hmem)⟩
  · rintro E₁ E₂ ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩
    refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun hc hd hmem ↦ ?_⟩
    rcases hmem with hm₁ | hm₂
    · exact h₁ hc (weaker hd (le_max_left _ _)) hm₁
    · exact h₂ hc (weaker hd (le_max_right _ _)) hm₂
  · intro y hy
    obtain ⟨B, r, hB, hr, hav⟩ := Motion.avoids (hsub hy)
    refine ⟨ball y r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr), B, hB, ?_⟩
    intro c n hc hd hmem
    exact (hav hc hd).not_gt (mem_ball.mp hmem)

/-- **`Clear.Core`-free frontier flatness on `model n c ∈ M`:**
Combining `RescalePowerFlat.boundary` on `frontier M` with `RescaleMotionInterior.avoids` on
`interior M` via `IsCompact.induction_on` on compact `MandelbrotArea.M` (plus
`RescaleMotionFloor.floor` and `RescalePowerModel.model_size`), every `c ∈ frontier M` with
`¬Ample c` eventually satisfies: at any `Contacts.Deep c n B` scale with `‖dyn c (n + 1)‖ ≤ A`
and `model n c ∈ M`, we have `1 / 1024 < ‖model n c‖ ≤ A` AND `model n` is `ε`-flat on the
`(1 + δ)`-shrunk proximity disk — **without any `Clear.Core` hypothesis**. -/
public theorem frontier_model_in_M_flat_of_not_ample
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        model n c ∈ MandelbrotArea.M →
        (1 / 1024 < ‖model n c‖ ∧ ‖model n c‖ ≤ A) ∧
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε := by
  have hMcomp : IsCompact MandelbrotArea.M := by
    rw [M_eq_multibrot]
    exact isCompact_multibrot
  have hMclosed : IsClosed MandelbrotArea.M := hMcomp.isClosed
  let P : Set ℂ → Prop := fun E ↦
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A → model n c ∈ E →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε
  have hP : P MandelbrotArea.M := by
    refine hMcomp.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨1, le_rfl, fun _ _ ↦ Eventually.of_forall fun _ _ _ hmem ↦ False.elim hmem⟩
    · rintro E₁ E₂ hE ⟨B, hB, h⟩
      refine ⟨B, hB, fun hc hna ↦ ?_⟩
      filter_upwards [h hc hna] with n hn hd hdyn hmem
      exact hn hd hdyn (hE hmem)
    · rintro E₁ E₂ ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩
      refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun hc hna ↦ ?_⟩
      filter_upwards [h₁ hc hna, h₂ hc hna] with n hn₁ hn₂ hd hdyn hmem
      exact hmem.elim
        (hn₁ (weaker hd (le_max_left _ _)) hdyn)
        (hn₂ (weaker hd (le_max_right _ _)) hdyn)
    · intro y hy
      by_cases hyf : y ∈ frontier MandelbrotArea.M
      · obtain ⟨B, r, hB, hr, hbd⟩ := Powers.boundary hA hδ hε hyf
        refine ⟨ball y r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr), B, hB, ?_⟩
        intro c hc hna
        filter_upwards [hbd (frontier_subset hc).2 hna] with n hn hd hdyn hmem
        exact hn hd hdyn (mem_ball.mp hmem)
      · have hyint : y ∈ _root_.interior MandelbrotArea.M := by
          by_contra hni
          exact hyf ⟨hMclosed.closure_eq.symm ▸ hy, hni⟩
        obtain ⟨B, r, hB, hr, hav⟩ := Motion.avoids hyint
        refine ⟨ball y r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr), B, hB, ?_⟩
        intro c hc _
        exact Eventually.of_forall fun n hd _ hmem ↦
          False.elim ((hav hc hd).not_gt (mem_ball.mp hmem))
  obtain ⟨B₀, hB₀, hflat⟩ := hP
  refine ⟨max B₀ 1000, hB₀.trans (le_max_left _ _), ?_⟩
  intro c hc hna
  filter_upwards [hflat hc hna] with n hn hd hdyn hmem
  refine ⟨⟨Motion.floor (frontier_subset hc).2 (weaker hd (le_max_right _ _)),
    model_size hdyn⟩, hn (weaker hd (le_max_left _ _)) hdyn hmem⟩

/-- Sharp escape-vs-flatness dichotomy on `frontier M` without `Clear.Core`: for `c ∈ frontier M`
with `¬Ample c`, eventually at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale, either
`model n c` escapes `MandelbrotArea.M` or `model n c` lies in the annulus `(1 / 1024, A]` and
`model n` is `ε`-flat on the `(1 + δ)`-shrunk proximity disk. -/
public theorem frontier_deep_model_escape_or_flat_dichotomy_of_not_ample
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ frontier MandelbrotArea.M → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        model n c ∉ MandelbrotArea.M ∨
        ((1 / 1024 < ‖model n c‖ ∧ ‖model n c‖ ≤ A) ∧
          ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε) := by
  obtain ⟨B, hB, hflat⟩ := frontier_model_in_M_flat_of_not_ample hA hδ hε
  refine ⟨B, hB, fun {c} hc hna ↦ ?_⟩
  filter_upwards [hflat hc hna] with n hn hd hdyn
  by_cases hmem : model n c ∈ MandelbrotArea.M
  · exact Or.inr (hn hd hdyn hmem)
  · exact Or.inl hmem

/-- Uniform `RescalePowerFlat.boundary` over any compact subset `D ⊆ frontier MandelbrotArea.M`
for arbitrary `c ∉ attracting` (no `c ∈ frontier M` or `Clear.Core` needed). -/
public theorem not_attracting_compact_frontier_flat_of_not_ample
    {D : Set ℂ} {A δ ε : ℝ} (hD : IsCompact D) (hsub : D ⊆ frontier MandelbrotArea.M)
    (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A → model n c ∈ D →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε := by
  let P : Set ℂ → Prop := fun E ↦
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A → model n c ∈ E →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ proximity c n → dist (model n a) (model n c) < ε
  change P D
  refine hD.induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨1, le_rfl, fun _ _ ↦ Eventually.of_forall fun _ _ _ hmem ↦ False.elim hmem⟩
  · rintro E₁ E₂ hE ⟨B, hB, h⟩
    refine ⟨B, hB, fun hc hna ↦ ?_⟩
    filter_upwards [h hc hna] with n hn hd hdyn hmem
    exact hn hd hdyn (hE hmem)
  · rintro E₁ E₂ ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩
    refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun hc hna ↦ ?_⟩
    filter_upwards [h₁ hc hna, h₂ hc hna] with n hn₁ hn₂ hd hdyn hmem
    exact hmem.elim
      (hn₁ (weaker hd (le_max_left _ _)) hdyn)
      (hn₂ (weaker hd (le_max_right _ _)) hdyn)
  · intro y hy
    obtain ⟨B, r, hB, hr, hbd⟩ := Powers.boundary hA hδ hε (hsub hy)
    refine ⟨ball y r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr), B, hB, ?_⟩
    intro c hc hna
    filter_upwards [hbd hc hna] with n hn hd hdyn hmem
    exact hn hd hdyn (mem_ball.mp hmem)

/-! ### 4. Planar zero-area (`volume = 0`) criteria -/

/-- Planar zero-area criterion (`Clear.Core`-free!): the set of `c ∈ frontier M` with
`InfiniteReturns c` where arbitrarily deep bounded-`dyn` scales have `model n c ∈ M` while
failing `ε`-flatness on the `(1 + δ)`-shrunk proximity disk has Lebesgue measure zero. -/
public theorem frontier_infiniteReturns_deep_model_in_M_nonflat_null
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧ InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧ model n c ∈ MandelbrotArea.M ∧
        ∃ a : ℂ, (1 + δ) * dist a c ≤ proximity c n ∧ ε ≤ dist (model n a) (model n c)} = 0 := by
  obtain ⟨B, hB, hflat⟩ := frontier_model_in_M_flat_of_not_ample hA hδ hε
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hfr, hinf, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hd, hdyn, hmem, a, ha, hge⟩, hn⟩ :=
    ((hfreq B hB).and_eventually (hflat hfr hna)).exists
  exact hge.not_gt ((hn hd hdyn hmem).2 a ha)

/-- Planar zero-area criterion: the set of `InfiniteReturns c` where arbitrarily deep
bounded-`dyn` scales land `model n c ∈ frontier M` while failing `ε`-flatness on the
`(1 + δ)`-shrunk proximity disk has Lebesgue measure zero. -/
public theorem infiniteReturns_deep_frontier_model_nonflat_null
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧ model n c ∈ frontier MandelbrotArea.M ∧
        ∃ a : ℂ, (1 + δ) * dist a c ≤ proximity c n ∧ ε ≤ dist (model n a) (model n c)} = 0 := by
  have hMcomp : IsCompact MandelbrotArea.M := by
    rw [M_eq_multibrot]
    exact isCompact_multibrot
  have hFcomp : IsCompact (frontier MandelbrotArea.M) :=
    hMcomp.of_isClosed_subset isClosed_frontier hMcomp.isClosed.frontier_subset
  obtain ⟨B, hB, hflat⟩ :=
    not_attracting_compact_frontier_flat_of_not_ample hFcomp Subset.rfl hA hδ hε
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hinf, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hd, hdyn, hmem, a, ha, hge⟩, hn⟩ :=
    ((hfreq B hB).and_eventually (hflat hinf.exceptional_mem.2 hna)).exists
  exact hge.not_gt (hn hd hdyn hmem a ha)

/-- Planar zero-area criterion from `RescalePowerFlat.flat`: for any limit of hyperbolic centers
`y ∈ closure centers  centers`, the set of `InfiniteReturns c` where arbitrarily deep
bounded-`dyn` scales visit arbitrarily small neighborhoods of `y` while failing `ε`-flatness on
the `(1 + δ)`-shrunk proximity disk has Lebesgue measure zero. -/
public theorem infiniteReturns_deep_closure_centers_nonflat_null
    {y : ℂ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε)
    (hy : y ∈ closure centers) (hyn : y ∉ centers) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B r : ℝ, 1 ≤ B → 0 < r → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧ dist (model n c) y < r ∧
        ∃ a : ℂ, (1 + δ) * dist a c ≤ proximity c n ∧ ε ≤ dist (model n a) (model n c)} = 0 := by
  obtain ⟨B, r, hB, hr, hflat⟩ := Powers.flat hA hδ hε hy hyn
  refine measure_mono_null (t := {c : ℂ | c ∈ MandelbrotArea.M ∧ Ample c}) ?_ ample_null
  rintro c ⟨hinf, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hd, hdyn, hdist, a, ha, hge⟩, hn⟩ :=
    ((hfreq B r hB hr).and_eventually (hflat hinf.exceptional_mem.2 hna)).exists
  exact hge.not_gt (hn hd hdyn hdist a ha)

end
end MandelbrotArea.Periods
