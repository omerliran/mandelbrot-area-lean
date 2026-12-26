module

public import MandelbrotArea.PrimaryLiftBasic
import MandelbrotArea.DiskSystemCompact
import MandelbrotArea.DiskSystemMarks
import MandelbrotArea.DiskSystemPiece

/-!
# The primary cores form a closed forward-invariant set
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {c : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- The central core contains zero. At that residue a forward step
uses one more depth of the source, and elsewhere it preserves depth.
Thus all critical values belong to the union of the cores. -/
public theorem Tower.omitted (h : Tower b m c ψ φ s G) (p : 0 < m) :
    Omitted c (cores m c ψ φ s G) := by
  have zero : (0:ℂ) ∈ cores m c ψ φ s G := by
    refine mem_iUnion₂.mpr ⟨0,Nat.zero_le _,mem_iInter.mpr fun j => ?_⟩
    have t := h.legs.orbit (h.full.weak (1+j)) h.slice (Nat.zero_le m)
      (j := j) (l := 0) le_rfl
    simpa using interior_subset t
  have a := h.full.weak 0
  have step : MapsTo (quad c) (cores m c ψ φ s G) (cores m c ψ φ s G) := by
    intro z hz
    obtain ⟨i,q,u⟩ := mem_iUnion₂.mp hz
    rcases Nat.eq_zero_or_pos i with rfl | e
    · refine mem_iUnion₂.mpr ⟨1,p,mem_iInter.mpr fun j => ?_⟩
      rw [← mem_preimage,h.legs.inverse a h.slice p j]
      exact mem_iInter.mp u (j+1)
    refine mem_iUnion₂.mpr ⟨(i+1)%(m+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)),
      mem_iInter.mpr fun j => ?_⟩
    rw [← h.legs.forward a h.slice e q j]
    exact mem_image_of_mem _ (mem_iInter.mp u j)
  refine ⟨?_,fun j => ?_,step⟩
  · change IsClosed (⋃ i ∈ Set.Iic m, core m c ψ φ s G i)
    exact (finite_Iic m).isClosed_biUnion fun _ q => isClosed_iInter fun j =>
      (h.legs.piece_compact a h.slice q j).isClosed
  rw [← zero_start]
  exact step.iterate (j+1) zero

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
