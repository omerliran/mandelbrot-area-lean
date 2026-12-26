module

public import MandelbrotArea.VisitChangeBasic

/-!
# Detecting physical contacts from a projected vertical
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {M : Set ℂ} {D : ℂ → Set ℂ} {x : ℂ} {n : ℕ} {s t : ℝ}

public theorem DiskMatch.hit_iff (p₀ : DiskMatch B x n M D)
    (d : Recovered x n P (E.physical J) G F)
    (l : s ∈ E.baseInterval) (j : s ∈ J) (v₀ : t ∈ Icc (0:ℝ) 1) :
    P (E.rise G s t) ∉ B.region ↔ ∃ a, DiskHit M D (E.leaf s) t a := by
  rw [Passage.rise,d.lift.proj _ (Passage.leaf_physical l j v₀)]
  change E.leaf s t ∉ (quad x)^[n] ⁻¹' B.region ↔ _
  rw [p₀.outside,mem_compl_iff,not_not,mem_iUnion₂]
  constructor
  · rintro ⟨a,m,h⟩
    exact ⟨a,v₀,m,h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,h.mark,h.point⟩

public theorem Recovered.rise_into (d : Recovered x n P (E.physical J) G F)
    (l : s ∈ E.baseInterval) (j : s ∈ J) :
    MapsTo (E.rise G s) (Icc 0 1) disk :=
  d.lift.into.comp (Passage.leaf_physical l j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
