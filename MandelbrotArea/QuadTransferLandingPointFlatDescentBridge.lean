module

public import MandelbrotArea.QuadTransferLandingCasesCrowdingBridge
public import MandelbrotArea.LandingDivisor

/-!
# Pass 94: `LandingPoint` Clearance Nullity, `coreExceptional` `Synchronized ∨ (Flat ∧ Crowded Candidate)` Dichotomy, `Fast.descend`, and `LandingDivisor`

Bridges prebuilt `LandingPoint`, `LandingFlat`, `LandingFast`, `LandingDescent`, and `LandingDivisor`
directly onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_clearance_unsynchronized_null`: zero-area elimination inside `InfiniteReturns`
   of parameters where every `Candidate c x` escapes superpolynomial crowding at some `(p, ε)`
   while failing `Synchronized c A` for all `A > 0`.
2. `coreExceptional_synchronized_or_flat_crowded_candidate`: exact dichotomy on every
   `InfiniteReturns c` in `coreExceptional`: either `∃ A > 0, Supply c A ∧ Synchronized c A`
   or `Nonempty (Landing.Flat c)` together with a `Candidate c x` crowded to superpolynomial
   order `ε * R ^ p` for every `p : ℕ` and `ε > 0`.
3. `coreExceptional_clearance_forces_synchronized`: on `InfiniteReturns ∩ coreExceptional`,
   escaping superpolynomial crowding at every `Candidate c x` forces `∃ A > 0, Supply c A ∧ Synchronized c A`.
4. `infiniteReturns_no_supply_superpolynomial_descent`: on every `InfiniteReturns c` lacking
   `Supply`, for every `p : ℕ` and `A ≥ (2 * 10 ^ 60) ^ p`, produces `r > 0` with both
   `Fast.jump` (`A * ‖dyn c k‖ < ‖dyn c q‖`) and `Fast.descend`.
5. `landing_window_recurrence_decay_and_flat_candidate`: packages `Minima.Window.step`,
   `Minima.Window.decay`, and `Flat.candidate`.
6. `landing_divisor_real_row_divisibility`: packages `rows_dvd`, `mark_order`, `record_dvd`,
   and `contact_dvd` for real-slice `Row t p` and `Row t q`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferLandingPointFlatDescentBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Segment.Records

/-- **Zero-area elimination of unsynchronized `InfiniteReturns` parameters whose candidates escape superpolynomial crowding:** -/
public theorem infiniteReturns_clearance_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      (∀ x, Candidate c x → ∃ (p : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → ∃ q U V R, Level c q U V ∧ Multiples c q R ∧ R < δ ∧
          ¬ Crowded c q U x (ε * R ^ p)) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hcl, huns⟩
  exact ⟨hinf, Landing.criterion hinf (Landing.of_clearance hinf hcl) huns⟩

/-- **Exact dichotomy on `InfiniteReturns ∩ coreExceptional`: either `Supply ∧ Synchronized`
or `Nonempty (Landing.Flat c)` together with a superpolynomially crowded `Candidate c x`:** -/
public theorem coreExceptional_synchronized_or_flat_crowded_candidate {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∃ A : ℝ, 0 < A ∧ Supply c A ∧ Synchronized c A) ∨
    (Nonempty (Landing.Flat c) ∧
      ∃ x, Candidate c x ∧ ∀ (p : ℕ) (ε : ℝ), 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ {q U V R}, Level c q U V → Multiples c q R →
          R < δ → Crowded c q U x (ε * R ^ p)) := by
  by_cases hsup : ∃ B : ℝ, 0 < B ∧ Supply c B
  · obtain ⟨A, hA, hs⟩ := hsup
    exact Or.inl ⟨A, hA, hs, hs.synchronized hinf hc.2.2.2.2.2.2 hA⟩
  · exact Or.inr ⟨Landing.flat hinf hsup, Landing.exceptional_point hinf hsup⟩

/-- **On `InfiniteReturns ∩ coreExceptional`, escaping superpolynomial crowding at every `Candidate` forces `Supply ∧ Synchronized`:** -/
public theorem coreExceptional_clearance_forces_synchronized {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    (hcl : ∀ x, Candidate c x → ∃ (p : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ δ : ℝ, 0 < δ → ∃ q U V R, Level c q U V ∧ Multiples c q R ∧ R < δ ∧
        ¬ Crowded c q U x (ε * R ^ p)) :
    ∃ A : ℝ, 0 < A ∧ Supply c A ∧ Synchronized c A := by
  obtain ⟨A, hA, hs⟩ := Landing.of_clearance hinf hcl
  exact ⟨A, hA, hs, hs.synchronized hinf hc.2.2.2.2.2.2 hA⟩

/-- **Superpolynomial `Fast.jump` and `Fast.descend` on every `InfiniteReturns c` lacking `Supply`:** -/
public theorem infiniteReturns_no_supply_superpolynomial_descent {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hnosup : ¬ ∃ B : ℝ, 0 < B ∧ Supply c B)
    (p : ℕ) {A : ℝ} (hAp : (2 * 10 ^ 60 : ℝ) ^ p ≤ A) :
    ∃ r : ℝ, 0 < r ∧
      (∀ {k q : ℕ}, Previous c k q (2 * size c q) → size c q < r →
        A * ‖dyn c k‖ < ‖dyn c q‖) ∧
      (∀ {q : ℕ}, ‖dyn c q‖ ≤ A → 0 < q → size c q < r →
        ∃ j, 0 < j ∧ j < q ∧ r ≤ size c j ∧ size c j < 2 * 10 ^ 60 * r ∧
          (size c j) ^ p * ‖dyn c j‖ < (size c q) ^ p * ‖dyn c q‖) := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hAp
  obtain ⟨r, hr, hfast⟩ := Landing.fast_of_failure hnosup hA
  exact ⟨r, hr,
    fun hprev hlt ↦ hfast.jump hinf hprev hlt,
    fun hdyn hq hlt ↦ hfast.descend hinf hAp hdyn hq hlt⟩

/-- **`Minima.Window` weight recurrence/decay and `Flat.candidate`:** -/
public theorem landing_window_recurrence_decay_and_flat_candidate {c : ℂ} :
    (∀ (path : Landing.Minima.Window c) (j : ℤ),
      path.weight j = 2 * ‖path.mark (j + 1)‖ * path.weight (j + 1)) ∧
    (∀ (path : Landing.Minima.Window c) (p : ℕ) {r : ℝ}, 0 < r →
      Landing.Fast c r ((2 * 10 ^ 60) ^ p) → ∀ j : ℤ, r ^ p * path.weight j ≤ ‖path.mark j‖ ^ p) ∧
    (∀ (a : Landing.Flat c), Candidate c (a.mark 1)) :=
  ⟨fun path j ↦ path.step j,
   fun path p _ hr hd j ↦ path.decay p hr hd j,
   fun a ↦ a.candidate⟩

/-- **Real-slice arithmetic divisibility and mark ordering for `Row t p` and `Row t q` (`LandingDivisor`):** -/
public theorem landing_divisor_real_row_divisibility {t : ℝ} {p q : ℕ}
    (hp : Row t p) (hq : Row t q) :
    (p ≤ q → p ∣ q) ∧
    (∀ {i j : ℕ}, p ≤ q → i < q → j < q → p ∣ i + 1 → ¬ p ∣ j + 1 →
      Rigidity.Segment.mark q i t < Rigidity.Segment.mark q j t) ∧
    (∀ {i : ℕ}, p ≤ i + 1 → i < q → Low (tags q t) i → p ∣ i + 1) ∧
    (∀ {i : ℕ} {R s : ℝ}, p ≤ i + 1 → i < q → Rigidity.Segment.Touch q i t R s → p ∣ i + 1) :=
  ⟨fun hle ↦ Landing.rows_dvd hp hq hle,
   fun hle hi hj hd hnd ↦ Landing.mark_order hp hq hle hi hj hd hnd,
   fun hpi hi hlow ↦ Landing.record_dvd hp hq hpi hi hlow,
   fun hpi hi htouch ↦ Landing.contact_dvd hp hq hpi hi htouch⟩

end
end MandelbrotArea.Periods.QuadTransferLandingPointFlatDescentBridge
