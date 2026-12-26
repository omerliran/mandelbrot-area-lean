module

public import MandelbrotArea.PrimaryMotionBasic
import MandelbrotArea.PrimaryLiftMove
import MandelbrotArea.ReturnFrameDisk

/-!
# Labels and pushes for weak return frames

The physical target contains both the initial mark and its full return.
Separation keeps the other marks outside. A common central component of
two sources therefore supports a push admissible in both targets.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n : ℕ} {x : ℂ} {ψ φ g f : ℂ → ℂ} {b : Sizes}

public theorem Weak.pocket (h : Weak b m n x ψ φ) :
    Pocket m x (physical m x '' (φ '' disk)) := by
  have z := h.return_map.critical_mem
  refine ⟨⟨_,physical_map h.base.target h.base.ne⟩,h.return_map.inside (subset_closure z),
    h.return_map.maps z,?_⟩
  intro i p q a
  exact disjoint_left.mp (h.base.outside i p q) (mem_image_of_mem _ z) a

public theorem Weak.distinct_labels (h : Weak b m n x ψ φ) :
    ∀ {i j : ℕ}, i ≤ m → j ≤ m → (quad x)^[i] 0 = (quad x)^[j] 0 → i = j := by
  have sep {i j : ℕ} (lt : i < j) (le : j ≤ m) : (quad x)^[i] 0 ≠ (quad x)^[j] 0 := by
    intro e
    rcases Nat.eq_zero_or_pos i with rfl | p
    · exact h.pocket.avoids j lt le (e ▸ h.pocket.zero)
    exact disjoint_left.mp (h.base.tower i j p lt le) ⟨0,h.return_map.critical_mem,e⟩
      (mem_image_of_mem _ h.return_map.critical_mem)
  intro i j p q e
  exact le_antisymm (le_of_not_gt fun t => sep t p e.symm) (le_of_not_gt fun t => sep t q e)

public theorem Weak.common_push (h : Weak b m n x ψ φ) (w : Weak b m n x g f)
    (e : critical m x ∈ connectedComponentIn
      ((physical m x '' (ψ '' disk)) ∩ (physical m x '' (g '' disk))) 0) :
    ∃ P, Push m x (physical m x '' (φ '' disk)) P ∧ Push m x (physical m x '' (f '' disk)) P := by
  obtain ⟨P,v,K,k,s,t⟩ := compact_move
    (h.return_map.open_source.inter w.return_map.open_source).connectedComponentIn
    isPreconnected_connectedComponentIn e
    (mem_connectedComponentIn ⟨h.return_map.critical_mem,w.return_map.critical_mem⟩)
  have y : P ((quad x)^[m+1] 0) = 0 := by
    rw [← eval_critical,eval_succ]
    exact v
  have sub := s.trans (connectedComponentIn_subset _ _)
  exact ⟨P,⟨y,K,k,fun _ a => h.return_map.inside (subset_closure (sub a).1),t⟩,
    ⟨y,K,k,fun _ a => w.return_map.inside (subset_closure (sub a).2),t⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
