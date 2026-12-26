module

public import MandelbrotArea.VisitMatchBasic

/-!
# First physical arrival gives first contact with the lifted component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {P F G : ℂ → ℂ} {T W M : Set ℂ} {D : ℂ → Set ℂ}
  {x a : ℂ} {n : ℕ} {s t : ℝ} {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}

public theorem usesRecord.first_on (j : usesRecord E f R C a c₀ s t)
    (c : Recovered x n P (E.physical (E.trimmed (roofExceptions R))) G F)
    (p : DiskMatch B x n M D) (v : T ∈ B.lifted P) (u₀ : E.rise G s t ∈ T) :
    FirstOn E G (E.trimmed (roofExceptions R)) T s t := by
  have time := j.time
  obtain ⟨h, _, arrival, _⟩ := j
  have last := arrival.word.ends.2.1
  have recover (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : F (E.rise G s r) = E.leaf s r :=
    c.left (Passage.leaf_physical (Passage.trimmed_base h) h hr)
  have hit : F (E.rise G s t) ∈ D (stopMark c₀.1) := by
    rw [recover t last.time]
    exact last.point
  have maps := c.sheet.one_disk v p.layer p.finite p.outside last.mark u₀ hit
  refine ⟨h, time, u₀, ?_⟩
  intro r hr member
  apply arrival.miss hr
  rw [← recover r ⟨hr.1, hr.2.le.trans time.2⟩]
  exact maps member

end MandelbrotArea.Periods.Renorm.Coverage.Surface
