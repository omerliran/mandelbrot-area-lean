module

public import MandelbrotArea.StartIslandBasic

/-!
# Recovering the starting component in its primary disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {M Y : Set ℂ} {D : ℂ → Set ℂ}
  {x a : ℂ} {n : ℕ} {i : Idx} {s : ℝ}

public theorem Recovered.start_at (d : Recovered x n P (E.physical J) G F)
    (f : DiskLayer M D) (k : M.Finite)
    (e : (quad x)^[n] ⁻¹' B.region = (⋃ a ∈ M, D a)ᶜ)
    (v : a ∈ M) (l : A.island i = D a)
    (t : MapsTo (quad x)^[n] (A.island i) (B.island i))
    (y : MapsTo (E.foot G) E.baseInterval Y) (j : Y ∈ B.lifted P)
    (r : ∀ s ∈ E.baseInterval, P (E.foot G s) ∉ interior (B.island i))
    (b : s ∈ E.baseInterval) (c : E.leaf s 0 ∈ A.island i) :
    StartIsland E B x n P G F i Y := by
  refine ⟨j,t,?_,y,r⟩
  rw [l]
  refine d.sheet.one_disk j f k e v (y b) ?_
  have w : F (E.foot G s) = E.leaf s 0 := d.left (E.floor_physical J ⟨s,b,rfl⟩)
  rwa [w,← l]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
