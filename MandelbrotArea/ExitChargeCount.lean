module

public import MandelbrotArea.ExitChargeBasic

/-!
# Disjoint test intervals and a common density for selected exits
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m j q : ℕ} {M : Set ℂ} {D : ℂ → Set ℂ}
  {L : ℝ → ℂ} {V₀ : ℂ → ℝ} {ι : Type} {S : Layout (Fin (m+1))}

public theorem testCount_of_gaps {centers : Fin q → ℂ}
    (l : Injective centers) (u : DiskLayer M D)
    (t : ∀ i, ∃ s t b, DiskGap M D L s t (centers i) b ∧ Tested V₀ L (Ioo s t)) :
    TestCount V₀ L q := by
  choose left right b gap test using t
  refine ⟨fun i => Ioo (left i) (right i), fun i => (gap i).interval, ?_, test⟩
  intro i j ne
  exact (gap i).disjoint_of_left_ne (gap j) u (l.ne ne)

public theorem StripCost.sum_runs [Fintype ι] {ρ : ι → C(I,ℂ)} {r : ι → ℝ}
    (h : ∀ i, RunCost S x P j (ρ i) (r i)) :
    ∃ V, StripCost V (∑ i, r i) ∧ ∀ i, RunTest S x P j (ρ i) V := by
  unfold RunCost at h
  choose V cost test using h
  obtain ⟨bound, le⟩ := StripCost.sum cost
  exact ⟨_, bound, fun i => RunTest.increase (test i) (le i)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
