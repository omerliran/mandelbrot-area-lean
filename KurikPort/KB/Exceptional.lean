module

public import KB.SwarmCoverage

/-!
# Exceptional parameters after the infinite-return estimate

We use only the five statements which already have passing proofs in the
swarm. They are explicit hypotheses here. No precritical-landing estimate
is needed. The split is due to Sieve Finch (entry 1803, Cases.lean).
We make the infinite-return step unconditional using KB.SwarmCoverage.

The context below extends the very same `ScienceJournal` namespace as the
coverage theorem. Every field of `Branches` is copied from the corresponding
goal on the branch of the exceptional-set target.
-/

@[expose] public section
namespace ScienceJournal

namespace MandelbrotArea.Periods
open Filter

def Indifferent (c : ℂ) : Prop :=
  ∃ (q : ℕ) (z : ℂ), 0 < q ∧ (quad c)^[q] z = z ∧ ‖deriv ((quad c)^[q]) z‖ = 1

/-- Only nontrivial renormalizations (period at least two) count. -/
def NoRenormalization (c : ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Renorm.HasReturn c n

def CriticalRecurrent (c : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖(quad c)^[n] 0‖ < ε

end MandelbrotArea.Periods

/-- The other five statements in the swarm's area decomposition.
Each goal ID identifies one exact statement, including the implication
in the finite-return transfer. -/
structure Branches : Prop where
  /-- cddfe5 -/
  neutral :
    MeasureTheory.volume {c : ℂ | MandelbrotArea.Periods.Indifferent c} = 0
  /-- a0d49b -/
  nonrecurrent :
    MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
      MandelbrotArea.Periods.NoRenormalization c ∧ ¬ MandelbrotArea.Periods.Indifferent c ∧
      ¬ MandelbrotArea.Periods.CriticalRecurrent c} = 0
  /-- 4f6cde -/
  boundary :
    MeasureTheory.volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧
      MandelbrotArea.Periods.NoRenormalization c ∧ MandelbrotArea.Periods.CriticalRecurrent c ∧
      ¬ MandelbrotArea.Periods.Indifferent c} = 0
  /-- dbffc0 -/
  transfer :
    MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
        MandelbrotArea.Periods.NoRenormalization c} = 0 →
      MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
        ¬ MandelbrotArea.Periods.Renorm.InfiniteReturns c} = 0
  /-- 956bc1 -/
  inside :
    MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
        c ∈ interior MandelbrotArea.M ∧
        MandelbrotArea.Periods.NoRenormalization c ∧
        MandelbrotArea.Periods.CriticalRecurrent c ∧
        ¬ MandelbrotArea.Periods.Indifferent c} = 0

open Set MeasureTheory ScienceJournal.MandelbrotArea ScienceJournal.MandelbrotArea.Periods

theorem Branches.base (b : Branches) :
    volume {c : ℂ | c ∈ exceptional ∧ NoRenormalization c} = 0 := by
  refine measure_mono_null ?_ (measure_union_null
    (measure_union_null b.neutral b.nonrecurrent) (measure_union_null b.boundary b.inside))
  rintro c ⟨he, hnr⟩
  by_cases hi : Indifferent c
  · exact Or.inl (Or.inl hi)
  by_cases hr : CriticalRecurrent c
  · right
    by_cases h : c ∈ interior M
    · exact Or.inr ⟨he, h, hnr, hr, hi⟩
    exact Or.inl ⟨⟨subset_closure he.1, h⟩, hnr, hr, hi⟩
  exact Or.inl (Or.inr ⟨he, hnr, hi, hr⟩)

/-- Zero exceptional area, conditional only on the five other reviewed results. -/
theorem Branches.exceptional_null (b : Branches) :
    MeasureTheory.volume MandelbrotArea.Periods.exceptional = 0 := by
  refine measure_mono_null ?_ (measure_union_null (b.transfer b.base) infinite_returns_null)
  intro c hc
  exact (em (Renorm.InfiniteReturns c)).symm.imp_left (fun h => ⟨hc,h⟩)

theorem exceptional_eq : exceptional = _root_.MandelbrotArea.Periods.exceptional := by
  have hat : attracting = _root_.MandelbrotArea.Periods.attracting := by
    unfold attracting _root_.MandelbrotArea.Periods.attracting
    congr 1
    funext q
    unfold test _root_.MandelbrotArea.Periods.test
    simp only [orbit_eq]
  unfold exceptional _root_.MandelbrotArea.Periods.exceptional
  rw [hat]
  rfl

theorem Branches.project_null (b : Branches) :
    volume _root_.MandelbrotArea.Periods.exceptional = 0 := by
  rw [← exceptional_eq]
  exact b.exceptional_null

end ScienceJournal
