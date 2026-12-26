module

public import MandelbrotArea.VisitMatchBasic

/-!
# Projecting a recorded stopping point to its target island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {P F G : ℂ → ℂ} {W M : Set ℂ} {D : ℂ → Set ℂ}
  {x a : ℂ} {n : ℕ} {i : Idx} {s t : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}

public theorem usesRecord.over (j : usesRecord E f R C a c₀ s t)
    (c : Recovered x n P (E.physical (E.trimmed (roofExceptions R))) G F)
    (l : MapsTo (quad x)^[n] (D (stopMark c₀.1)) (B.island i)) :
    E.rise G s t ∈ overIsland P (B.island i) := by
  obtain ⟨q, _, u, _⟩ := j
  have stop := u.word.ends.2.1
  have m := Passage.leaf_physical (Passage.trimmed_base q) q stop.time
  refine ⟨c.lift.into m, ?_⟩
  rw [mem_preimage, Passage.rise, c.lift.proj _ m]
  exact l stop.point

end MandelbrotArea.Periods.Renorm.Coverage.Surface
