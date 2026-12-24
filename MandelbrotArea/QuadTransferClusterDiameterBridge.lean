module

public import MandelbrotArea.QuadTransferFlatScaledRotorBridge
public import MandelbrotArea.RescaleClusterTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Circuit.window → ClusterPath.surrounds and Closest-Center Diameter Bridges (Pass 36)

This module bridges `RescaleClusterSurround` (`ClusterPath.surrounds`) and
`RescaleClusterTest` (`ClusterPath.nearest` / `Diameter`) directly into the
`Contacts.Deep` + `Circuit.window` + Pass 31–32 `T`-free cubic signed-prefix framework:

1. **Explicit Closest-Center `ClusterPath.Diameter` (`c ∈ closure centers`):**
   - `closest_center_mem_prior_succ`: `(central (closest c n)).val ∈ prior (n + 1)`.
   - `shielded_closest_center_diameter_of_not_ample`: eliminates the existential center `a`
     in `ClusterPath.nearest`, proving `Diameter c (central (closest c n)).val n ε` at
     every sufficiently deep `Shielded c n B` scale on `c ∈ exceptional ∧ ¬Ample c ∧ c ∈ closure centers`.
   - `infiniteReturns_shielded_closest_center_no_diameter_null`: new planar zero-area criterion.
2. **`Circuit.window` Discharging `ClusterPath.surrounds` (No `c ∈ closure centers` Needed!):**
   - `deep_circuit_window_forces_cluster_crosses_or_island_of_not_ample`: for every center `a`
     of period `< k * (n + 1)`, `Circuit.window` at `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`
     discharges the topological enclosure hypothesis of `ClusterPath.surrounds` on `prior (n + 1)`,
     forcing `Crosses (prior (n + 1)) a r R ε ∨ ball c (d - r - ε / 2) ⊆ solid (island (prior (n + 1)) (closedBall a r) (ε / 2))`.
   - `deep_closest_center_crosses_or_island_of_not_ample`: explicit `a = (central (closest c n)).val`,
     `r = 0`, `d = proximity c n`, `R = 2 * proximity c n`, `ε = η * proximity c n` specialization
     giving either a `prior (n + 1)` crossing out to `2 * proximity c n` or enclosure of
     `ball c ((1 - η / 2) * proximity c n)` inside `solid (island ...)` — **with no `c ∈ closure centers` hypothesis**.
3. **Coupled Bundle & Zero-Area Criterion:**
   - `deep_closest_center_cluster_and_cubic_bundle_of_not_ample`: fuses the `closure centers`-free
     closest-center crossing-or-island theorem with Pass 31–32's `T`-free return & multiple-index
     cubic signed-prefix smallness.
   - `infiniteReturns_deep_closest_center_neither_crosses_nor_island_null`: new planar zero-area
     criterion (requiring no `c ∈ closure centers`!).
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Renorm.Recurrence
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.ClusterPath
open Ramified.Landing.FullPull.Gap

/-! ### 1. Explicit Closest-Center `ClusterPath.Diameter` -/

/-- The closest center `(central (closest c n)).val` always belongs to `prior (n + 1)`. -/
public lemma closest_center_mem_prior_succ (c : ℂ) (n : ℕ) :
    (central (closest c n)).val ∈ prior (n + 1) := by
  have hper : period (closest c n) ≤ n + 1 := (closest_spec c n).1
  have hpos : 0 < period (closest c n) := period_pos (closest c n)
  exact ⟨period (closest c n) - 1, by omega, (central_hit (closest c n)).hit⟩

/-- Eliminating the existential center `a` in `ClusterPath.nearest`: on
`c ∈ exceptional ∧ ¬Ample c ∧ c ∈ closure centers`, eventually every `Shielded c n B` scale
forces `Diameter c (central (closest c n)).val n ε`. -/
public theorem shielded_closest_center_diameter_of_not_ample
    {c : ℂ} {B ε : ℝ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hclos : c ∈ closure centers) (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Shielded c n B →
      Diameter c (central (closest c n)).val n ε := by
  filter_upwards [ClusterPath.nearest hexc hnotA hclos hB hε0 hε1] with n hN hSh
  obtain ⟨j, hj, hhit⟩ := closest_center_mem_prior_succ c n
  exact hN hSh (central (closest c n)).val ⟨j, Nat.lt_succ_iff.mp hj, hhit⟩ rfl

/-- Planar zero-area criterion for `InfiniteReturns c ∧ c ∈ closure centers` failing
`Diameter c (central (closest c n)).val n ε` infinitely often at `Shielded c n B` scales. -/
public theorem infiniteReturns_shielded_closest_center_no_diameter_null
    {B ε : ℝ} (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧ c ∈ closure centers ∧
      ∃ᶠ n : ℕ in atTop, Shielded c n B ∧
        ¬Diameter c (central (closest c n)).val n ε} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hSh, hnd⟩, hEv⟩ :=
    (hc.2.2.and_eventually
      (shielded_closest_center_diameter_of_not_ample
        hc.1.exceptional_mem hna hc.2.1 hB hε0 hε1)).exists
  exact hnd (hEv hSh)

/-! ### 2. `Circuit.window` Discharging `ClusterPath.surrounds` (No `closure centers` Needed!) -/

/-- `Circuit.window` discharges the topological enclosure hypothesis of `ClusterPath.surrounds`
on `prior (n + 1)`: on `c ∈ exceptional ∧ ¬Ample c`, at every sufficiently deep
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale, every center `a` of period `< k * (n + 1)`
satisfies either `Crosses (prior (n + 1)) a r R ε` or
`ball c (d - r - ε / 2) ⊆ solid (island (prior (n + 1)) (closedBall a r) (ε / 2))`. -/
public theorem deep_circuit_window_forces_cluster_crosses_or_island_of_not_ample
    {k : ℕ} {A L_c : ℝ} (hA : 1 ≤ A) (hLc : 1 ≤ L_c) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∀ {a : ℂ} {ε r d R : ℝ},
          (∃ i < k * (n + 1), critical i a = 0) →
          0 < ε → 0 ≤ r → r + ε ≤ d → d ≤ R →
          dist c a = d → R + d ≤ L_c * (ε / 18) →
          (∀ z ∈ prior (n + 1), d - r ≤ dist z c) →
          Crosses (prior (n + 1)) a r R ε ∨
            ball c (d - r - ε / 2) ⊆
              solid (island (prior (n + 1)) (closedBall a r) (ε / 2)) := by
  obtain ⟨B, hB, hWin⟩ := Circuit.window hLc hA k
  refine ⟨B, hB, fun {c} hexc hnotA ↦ ?_⟩
  filter_upwards [hWin hexc.2 hnotA] with n hW
  intro hDeep hDyn a ε r d R ⟨i, hik, hia⟩ hε hr hrd hdR hda hRd hsep
  refine ClusterPath.surrounds hε hr hrd hdR hda hsep ?_
  intro S hcomp hconn hcS hsub hfar haS
  let D : ℝ := ε / 18
  have hD : 0 < D := by positivity
  have hSsub : S ⊆ closedBall c (L_c * D) := hsub.trans (closedBall_subset_closedBall hRd)
  have hclr : ∀ y ∈ S, clear y (9 * D) (n + 1) := by
    intro y hy w hw j hj hzero
    have hlt : dist w y < 9 * D := mem_ball.mp hw
    have hge : ε / 2 ≤ dist y w := hfar y hy w ⟨j, hj, hzero⟩
    rw [dist_comm] at hge
    have heq : 9 * D = ε / 2 := by dsimp only [D]; ring
    linarith
  exact hW hDyn hDeep hD hcomp hconn hcS hSsub hclr a haS i hik hia

/-- `closure centers`-free closest-center crossing-or-island dichotomy at `Contacts.Deep`
scales on `c ∈ exceptional ∧ ¬Ample c`: for every `A ≥ 1` and `η ∈ (0, 1]`, there exists
`B ≥ 1` such that eventually at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale,
either `prior (n + 1)` links `(central (closest c n)).val` out to `2 * proximity c n` at
mesh `η * proximity c n`, OR `ball c ((1 - η / 2) * proximity c n)` is enclosed in
`solid (island (prior (n + 1)) (closedBall (central (closest c n)).val 0) (η * proximity c n / 2))`. -/
public theorem deep_closest_center_crosses_or_island_of_not_ample
    {A η : ℝ} (hA : 1 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        Crosses (prior (n + 1)) (central (closest c n)).val 0
            (2 * proximity c n) (η * proximity c n) ∨
          ball c ((1 - η / 2) * proximity c n) ⊆
            solid (island (prior (n + 1))
              (closedBall (central (closest c n)).val 0) (η * proximity c n / 2)) := by
  let L_c : ℝ := 54 / η
  have hLc : 1 ≤ L_c := by
    rw [le_div_iff₀ hη0]
    linarith
  obtain ⟨B, hB, hSurr⟩ :=
    deep_circuit_window_forces_cluster_crosses_or_island_of_not_ample (k := 1) hA hLc
  refine ⟨B, hB, fun {c} hexc hnotA ↦ ?_⟩
  filter_upwards [hSurr hexc hnotA] with n hS
  intro hDeep hDyn
  have hp : 0 < proximity c n := proximity_pos hexc.2 n
  obtain ⟨i, hi, hhit⟩ := closest_center_mem_prior_succ c n
  have hcenter : ∃ i < 1 * (n + 1), critical i (central (closest c n)).val = 0 :=
    ⟨i, by simpa using hi, hhit⟩
  have hε : 0 < η * proximity c n := mul_pos hη0 hp
  have hrd : (0 : ℝ) + η * proximity c n ≤ proximity c n := by nlinarith
  have hdR : proximity c n ≤ 2 * proximity c n := by linarith
  have hRd : 2 * proximity c n + proximity c n ≤ L_c * (η * proximity c n / 18) := by
    have heq : L_c * (η * proximity c n / 18) = 3 * proximity c n := by
      dsimp only [L_c]
      field_simp [hη0.ne']
      ring
    linarith
  have hsep : ∀ z ∈ prior (n + 1), proximity c n - 0 ≤ dist z c := by
    rintro z ⟨j, hj, hzj⟩
    rw [sub_zero]
    by_contra hlt
    exact gap_clear c n z (mem_ball.mpr (not_le.mp hlt)) j hj hzj
  have hres := hS hDeep hDyn hcenter hε le_rfl hrd hdR rfl hRd hsep
  have hrad : proximity c n - 0 - η * proximity c n / 2 = (1 - η / 2) * proximity c n := by ring
  simpa only [hrad] using hres

/-! ### 3. Coupled Bundle & `closure centers`-Free Zero-Area Criterion -/

/-- Fuses the `closure centers`-free closest-center crossing-or-island dichotomy with
Pass 31–32's `T`-free return & multiple-index cubic signed-prefix smallness on
`InfiniteReturns c ∧ ¬Ample c`. -/
public theorem deep_closest_center_cluster_and_cubic_bundle_of_not_ample
    {j : ℕ} {A δ η ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (Crosses (prior (n + 1)) (central (closest c n)).val 0
            (2 * proximity c n) (η * proximity c n) ∨
          ball c ((1 - η / 2) * proximity c n) ⊆
            solid (island (prior (n + 1))
              (closedBall (central (closest c n)).val 0) (η * proximity c n / 2))) ∧
        ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
            (proximity c n / (1 + δ)) ^ 2 ≤ ε ∧
        ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
            ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  obtain ⟨B₁, hB₁, hCl⟩ := deep_closest_center_crosses_or_island_of_not_ample hA hη0 hη1
  obtain ⟨B₂, hB₂, hYC⟩ :=
    younger_and_deep_multiple_index_cubic_obstruction_of_not_ample (j := j) hA hδ hε
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} hinf hnotA ↦ ?_⟩
  filter_upwards [hCl hinf.exceptional_mem hnotA, (hYC hinf hnotA).2] with n hC hCub
  intro hDeep hDyn
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (hDeep i hi)
  exact ⟨hC hD1 hDyn, (hCub hD2 hDyn).1, (hCub hD2 hDyn).2⟩

/-- `closure centers`-free planar zero-area criterion for violating the closest-center
crossing-or-island dichotomy at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_closest_center_neither_crosses_nor_island_null
    {A η : ℝ} (hA : 1 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ¬Crosses (prior (n + 1)) (central (closest c n)).val 0
            (2 * proximity c n) (η * proximity c n) ∧
        ¬(ball c ((1 - η / 2) * proximity c n) ⊆
            solid (island (prior (n + 1))
              (closedBall (central (closest c n)).val 0) (η * proximity c n / 2)))} = 0 := by
  obtain ⟨B, hB, hCl⟩ := deep_closest_center_crosses_or_island_of_not_ample hA hη0 hη1
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, hnc, hni⟩, hEv⟩ :=
    ((hc.2 B hB).and_eventually (hCl hc.1.exceptional_mem hna)).exists
  rcases hEv hDeep hDyn with hcr | hisl
  · exact hnc hcr
  · exact hni hisl

end
end MandelbrotArea.Periods
