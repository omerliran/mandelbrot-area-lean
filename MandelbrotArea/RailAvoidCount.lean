module

public import MandelbrotArea.RailAvoidBasic

/-!
# Counting puncture tests and possible sign sets on the visited disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Z : Set ℂ} {D : ℂ → Set ℂ} {A : Finset ℂ} {d : ℕ}

public theorem railTests_bound (s : Z.Finite)
    (h : ∀ a ∈ A, (D a ∩ Z).ncard ≤ d) :
    (railTests Z D A).ncard ≤ d * A.card := by
  rw [Nat.mul_comm]
  exact (finite_union_size (U := fun a => D a ∩ Z) (q := A.card) (n := d)
    A.finite_toSet (by simp) (fun a t => ⟨s.subset inter_subset_right,h a t⟩)).2

public theorem railSigns_bound (s : Z.Finite)
    (h : ∀ a ∈ A, (D a ∩ Z).ncard ≤ d) :
    (𝒫 (railTests Z D A)).ncard ≤ 2 ^ (d * A.card) := by
  rw [ncard_powerset _ (s.subset (railTests_sub Z D A))]
  exact Nat.pow_le_pow_right (by decide) (railTests_bound s h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
