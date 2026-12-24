module

public import MandelbrotArea.QuadTransferLandingPointFlatDescentBridge
public import MandelbrotArea.LandingAnnulus
public import MandelbrotArea.LandingCutoff
public import MandelbrotArea.LandingLevels

/-!
# Pass 95: `LandingLevels` & `LandingAnnulus` Nullity, `Synchronized ∨ (Vanish ∧ Superpolynomial Levels)` Dichotomy, and `LandingCutoff`

Bridges prebuilt `LandingLevels`, `LandingAnnulus`, `LandingCentral`, `LandingConsistent`,
and `LandingCutoff` onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_polynomially_small_levels_unsynchronized_null`: zero-area elimination
   inside `InfiniteReturns` of unsynchronized parameters admitting infinitely many levels
   `Level c q U V` with `filled ((quad c)^[q]) U ⊆ closedBall 0 R` and `(q : ℝ) * R ^ p ≤ B`.
2. `infiniteReturns_nonvanishing_annuli_unsynchronized_null`: zero-area elimination inside
   `InfiniteReturns` of unsynchronized parameters where `Vanish c R` fails at arbitrarily small `R`.
3. `coreExceptional_synchronized_or_vanish_and_superpolynomial_levels`: exact dichotomy on
   `InfiniteReturns ∩ coreExceptional`: either `∃ A > 0, Supply c A ∧ Synchronized c A`, or
   all small annuli vanish (`Vanish c R` on `(0, r]`) AND every renormalization level radius
   decays slower than every negative power of `q` (`(q : ℝ) * R ^ p → ∞` and `C ≤ q ^ 3 * R ^ p`).
4. `coreExceptional_polynomially_small_levels_forces_synchronized`: on `InfiniteReturns ∩ coreExceptional`,
   infinitely many levels with `(q : ℝ) * R ^ p ≤ B` force `∃ A > 0, Supply c A ∧ Synchronized c A`.
5. `infiniteReturns_annuli_dichotomy_and_central_earlier`: packages universal `Landing.annuli`
   and `LandingCentral` (`Multiples.central` + `Flat.earlier`).
6. `landing_real_consistent_and_cutoff_laws`: packages `same_radius`, `drop_level`,
   `nested_period`, `lower_period`, and `doubling` on real-slice `Row`s.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferLandingLevelsAnnulusCutoffBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Schottky
open MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Segment.Records

/-- **Zero-area elimination of unsynchronized `InfiniteReturns` parameters with polynomially small renormalization levels:** -/
public theorem infiniteReturns_polynomially_small_levels_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      (∃ (B : ℝ) (p : ℕ), ∃ᶠ q : ℕ in atTop, ∃ U V R, Level c q U V ∧
        (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) ∧ (q : ℝ) * R ^ p ≤ B) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, ⟨B, p, hlev⟩, huns⟩
  exact ⟨hinf, Landing.criterion hinf (Landing.of_levels hinf B p hlev) huns⟩

/-- **Zero-area elimination of unsynchronized `InfiniteReturns` parameters with arbitrarily small non-vanishing annuli:** -/
public theorem infiniteReturns_nonvanishing_annuli_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      (∀ r : ℝ, 0 < r → ∃ R : ℝ, 0 < R ∧ R ≤ r ∧ ¬ Vanish c R) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hnovan, huns⟩
  have hsup : ∃ A : ℝ, 0 < A ∧ Supply c A := by
    rcases Landing.alternative hinf with h | ⟨r, hr, hvan⟩
    · exact h
    · obtain ⟨R, hR0, hRr, hnv⟩ := hnovan r hr
      exact (hnv (hvan R hR0 hRr)).elim
  exact ⟨hinf, Landing.criterion hinf hsup huns⟩

/-- **Exact dichotomy on `InfiniteReturns ∩ coreExceptional`: either `Supply ∧ Synchronized`
or small-radius `Vanish` together with superpolynomially slow renormalization levels:** -/
public theorem coreExceptional_synchronized_or_vanish_and_superpolynomial_levels {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∃ A : ℝ, 0 < A ∧ Supply c A ∧ Synchronized c A) ∨
    ((∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R ≤ r → Vanish c R) ∧
      (∀ (B : ℝ) (p : ℕ), ∀ᶠ q : ℕ in atTop, ∀ {U V R}, Level c q U V →
        (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) → B < (q : ℝ) * R ^ p) ∧
      (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {q U V R}, Level c q U V →
        (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) → C ≤ (q : ℝ) ^ 3 * R ^ p)) := by
  by_cases hsup : ∃ B : ℝ, 0 < B ∧ Supply c B
  · obtain ⟨A, hA, hs⟩ := hsup
    exact Or.inl ⟨A, hA, hs, hs.synchronized hinf hc.2.2.2.2.2.2 hA⟩
  · refine Or.inr ⟨?_, fun B p ↦ Landing.level_rate hinf hsup B p,
      fun p ↦ Landing.level_power hinf hsup p⟩
    rcases Landing.alternative hinf with h | hvan
    · exact (hsup h).elim
    · exact hvan

/-- **On `InfiniteReturns ∩ coreExceptional`, polynomially small levels force `Supply ∧ Synchronized`:** -/
public theorem coreExceptional_polynomially_small_levels_forces_synchronized {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    (B : ℝ) (p : ℕ)
    (hlev : ∃ᶠ q : ℕ in atTop, ∃ U V R, Level c q U V ∧
      (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) ∧ (q : ℝ) * R ^ p ≤ B) :
    ∃ A : ℝ, 0 < A ∧ Supply c A ∧ Synchronized c A := by
  obtain ⟨A, hA, hs⟩ := Landing.of_levels hinf B p hlev
  exact ⟨A, hA, hs, hs.synchronized hinf hc.2.2.2.2.2.2 hA⟩

/-- **Universal `Landing.annuli` dichotomy and `LandingCentral` (`Multiples.central` + `Flat.earlier`):** -/
public theorem infiniteReturns_annuli_dichotomy_and_central_earlier :
    (∃ A : ℝ, 0 < A ∧ ∀ c : ℂ, Renorm.InfiniteReturns c → ∀ r : ℝ, 0 < r →
      Vanish c r ∨ ∃ n : ℕ, 0 < n ∧ ∃ z, ‖z‖ < 6 * 10 ^ 60 * r ∧ Slow c z n A 12) ∧
    (∀ {c x : ℂ} {q : ℕ} {U V : Set ℂ} {R : ℝ}, Multiples c q R → Renorm.InfiniteReturns c →
      Level c q U V → x ∈ orbitSet c → x ∈ filled ((quad c)^[q]) U → ‖x‖ ≤ R) ∧
    (∀ {c : ℂ} (a : Landing.Flat c) {q : ℕ} {U V : Set ℂ} {R : ℝ}, Renorm.InfiniteReturns c →
      Level c q U V → Multiples c q R → ∀ j : ℤ, R < ‖a.mark j‖ →
        ∃ n : ℕ, 0 < n ∧ n < q ∧ ‖a.mark (j - n)‖ ≤ R ∧
          a.mark (j + 1) ∈ orbitSet c ∩ tile c q U ((n + 1) % q)) :=
  ⟨Landing.annuli,
   fun hb hinf ht hp hk ↦ hb.central hinf ht hp hk,
   fun {_} a {_ _ _ _} hinf ht hb j hd ↦ a.earlier hinf ht hb j hd⟩

/-- **Real-slice `LandingConsistent` (`same_radius`, `drop_level`) and `LandingCutoff` (`nested_period`, `doubling`):** -/
public theorem landing_real_consistent_and_cutoff_laws {t : ℝ} {p q : ℕ}
    (hp : Row t p) (hq : Row t q) :
    (∀ {x z : ℂ}, Shadow t p (quad t x) → Shadow t q (quad t z) → p ≤ q →
      Ramified.radius t z q (q - p) = reach t x p ∧
      ∀ {i : ℕ}, i < p → Ramified.radius t z q (q - i) = Ramified.radius t x p (p - i)) ∧
    (∀ {z : ℂ} {j : ℕ} {H : ↑components}, Shadow t q (quad t z) →
      Stops t ((quad (t : ℂ))^[j] z) (q - j) H → (central H).val.im = 0 → j + p ≤ q →
      p ≤ period H ∧ p ∣ period H) ∧
    (∀ {z : ℂ} {j : ℕ} {H : ↑components}, Shadow t q (quad t z) →
      Stops t ((quad (t : ℂ))^[j] z) (q - j) H → (central H).val.im = 0 →
      q = 2 * p → 0 < j → j ≤ p →
      (central H).val = ↑hp.record.root ∧ period H = p ∧
        Ramified.radius t z q j = hp.record.root - t) :=
  ⟨fun hx hz hle ↦ ⟨Landing.drop_level hp hq hx hz hle,
     fun hi ↦ Landing.same_radius hp hq hx hz hle hi⟩,
   fun hz hk him hjp ↦ ⟨Landing.lower_period hp hq hz hk him hjp,
     Landing.nested_period hp hq hz hk him hjp⟩,
   fun hz hk him h2p hj0 hjp ↦ Landing.doubling hp hq hz hk him h2p hj0 hjp⟩

end
end MandelbrotArea.Periods.QuadTransferLandingLevelsAnnulusCutoffBridge
