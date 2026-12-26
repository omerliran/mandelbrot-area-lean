module

public import MandelbrotArea.FoldedRoomBasic

/-!
# Separation of intermediate images before a return
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {U V : Set ℂ}

public theorem tower_separate {m : ℕ} (f : ℂ → ℂ)
    (a : MapsTo f^[m+1] U V) (l : ∀ i : ℕ, 0 < i → i ≤ m → Disjoint (f^[i] '' U) V) :
    ∀ i j : ℕ, 0 < i → i < j → j ≤ m → Disjoint (f^[i] '' U) (f^[j] '' U) := by
  intro i j hi hij hj
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  refine disjoint_left.mp (l (m+1-j+i) (by omega) (by omega)) (mem_image_of_mem _ hx) ?_
  rw [iterate_add_apply, ← e, ← iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ m+1)]
  exact a hy

end MandelbrotArea.Periods.Renorm.Coverage.Surface
