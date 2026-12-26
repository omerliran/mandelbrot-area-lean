module

public import MandelbrotArea.BaseBufferBasic
import Mathlib.Tactic.NormNum

/-!
# Outer length lost by deleting a finite family of subsets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {J V : Set ℝ} {h : ℕ}

public theorem outer_losses {ι : Type} {L : Set ι} {D : ι → Set ℝ}
    (m : volume J ≠ ⊤) (k : L.Finite) (b : L.ncard ≤ h)
    (l : ∀ i ∈ L, D i ⊆ J) (c : ∀ i ∈ L, volume.real (D i) ≤ 20) (v : V ⊆ J) :
    volume.real V ≤ volume.real (V \ ⋃ i ∈ L, D i) + 20 * (h:ℝ) := by
  let W := ⋃ i ∈ L, D i
  have sub : W ⊆ J := iUnion₂_subset l
  have cover : V ⊆ (V \ W) ∪ W := by
    intro z j
    by_cases i : z ∈ W
    · exact .inr i
    · exact .inl ⟨j, i⟩
  have fin : volume ((V \ W) ∪ W) ≠ ⊤ :=
    measure_ne_top_of_subset (union_subset (sdiff_subset.trans v) sub) m
  refine (measureReal_mono cover fin).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  have q : volume.real W ≤ ∑ i ∈ k.toFinset, volume.real (D i) := by
    simpa only [W, Set.Finite.mem_toFinset] using
      (measureReal_biUnion_finset_le (μ := volume) k.toFinset D)
  refine q.trans ((Finset.sum_le_sum (g := fun _ => (20:ℝ))
    (fun i j => c i (k.mem_toFinset.mp j))).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← ncard_eq_toFinset_card L k]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (by norm_num)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
