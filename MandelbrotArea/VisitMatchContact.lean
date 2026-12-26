module

public import MandelbrotArea.VisitMatchBasic

/-!
# A lifted component through a contact determines the physical disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {T M : Set ℂ} {D : ℂ → Set ℂ}
  {x z a : ℂ} {n : ℕ} {s t : ℝ}

public theorem DiskMatch.contact (p : DiskMatch B x n M D)
    (c : Recovered x n P (E.physical J) G F) (m : s ∈ E.baseInterval) (j : s ∈ J)
    (e : t ∈ Icc (0:ℝ) 1) (v : a ∈ M) (u₀ : E.leaf s t ∈ D a) :
    ∃ T ∈ B.lifted P, E.rise G s t ∈ T ∧ MapsTo F T (D a) := by
  have w := Passage.leaf_physical m j e
  exact p.through c.sheet (c.lift.into w) v (by rwa [Passage.rise,c.left w])

public theorem DiskMatch.label_unique (p : DiskMatch B x n M D)
    (v : T ∈ B.lifted P) (i₀ : a ∈ M) (j : z ∈ M)
    (m : MapsTo F T (D a)) (l : MapsTo F T (D z)) : a = z := by
  obtain ⟨_,h⟩ := (Layout.lifted_path v).nonempty
  exact p.layer.unique i₀ j (m h) (l h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
