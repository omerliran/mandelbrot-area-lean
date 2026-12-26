import KB.SwarmCoverage

/-!
# Two interfaces for the coverage proof

The two statements use only the natural period and contact data and
the definitions of the chart, orbit and derivative. They introduce
no dependence on a particular construction of the tuning map.

The proof of `with_contacts` uses just the two interfaces in place of
the large unbounded and bounded contact arguments. The last theorem
discharges them using the existing development.
-/

namespace CoverageSplit

open MLC
open MandelbrotArea.Kurik.Rate

def LargeRatios : Prop :=
  ∀ {c : MLC.M} {Q : ℕ → ℕ}, StrictMono Q → Fib.AllRep c →
    (∀ j, Q j ∈ renPeriods c) →
    (∀ j, ∃ x ∈ Tun.Kn c (Q (j+1)), (f c)^[Q j] x = x) →
    (∀ B : ℕ, ∃ j, B * Q j < Q (j+1)) →
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ), 0 < n ∧ (f c)^[n] z = z ∧
      1 < ‖deriv (f c)^[n] z‖ ∧ ‖deriv (f c)^[n] z‖ < 1 + ε

def BoundedRatios : Prop :=
  ∀ {c : MLC.M} {Q : ℕ → ℕ} {b : ℕ}, StrictMono Q → Fib.AllRep c →
    (∀ j, Q j ∈ renPeriods c) →
    (∀ j, ∃ x ∈ Tun.Kn c (Q (j+1)), (f c)^[Q j] x = x) →
    (∀ j, Q (j+1) ≤ b * Q j) →
    Nonempty (Phases c)

section
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Coverage

theorem with_contacts (large : LargeRatios) (bounded : BoundedRatios) :
    ∀ c : ℂ, ScienceJournal.MandelbrotArea.Periods.Renorm.InfiniteReturns c →
      ScienceJournal.MandelbrotArea.Periods.Ample c := by
  intro c h
  apply ScienceJournal.MandelbrotArea.Periods.ample_of_project
  have hr := ScienceJournal.MandelbrotArea.Periods.returns_to_project h
  rcases primitive_or_satellite hr with hp | ⟨Q,Y,Z,u⟩
  · exact Surface.primitive_coverage hp
  let y : MLC.M := ⟨c, kurik_mem hr⟩
  let q := fun j => Q (j+1)
  have hs : StrictMono q := fun _ _ e => u.strict (Nat.add_lt_add_right e 1)
  have ht : ∀ j, ∃ x ∈ Tun.Kn y (q (j+1)), (f y)^[q j] x = x :=
    fun j => u.kurik_contact (j+1)
  by_cases hu : ∀ B : ℕ, ∃ j, B * q j < q (j+1)
  · exact kurik_ample_of_weak
      (large (c := y) hs (kurik_all_rep hr) u.kurik_period ht hu)
  push Not at hu
  obtain ⟨b,hb⟩ := hu
  obtain ⟨P⟩ := bounded (c := y) (b := b) hs (kurik_all_rep hr) u.kurik_period ht hb
  exact ample_of_phases hr P

end

theorem large : LargeRatios :=
  @MandelbrotArea.Kurik.unbounded_contact_cycles

theorem bounded : BoundedRatios := by
  intro c Q b hQ hr hp ht hb
  exact (phases_of_bounded_contact hQ hr hp ht hb).1

theorem assembled :
    ∀ c : ℂ, ScienceJournal.MandelbrotArea.Periods.Renorm.InfiniteReturns c →
      ScienceJournal.MandelbrotArea.Periods.Ample c :=
  with_contacts large bounded

#print axioms with_contacts
#print axioms large
#print axioms bounded
#print axioms assembled

end CoverageSplit
