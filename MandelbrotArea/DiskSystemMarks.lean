module

public import MandelbrotArea.DiskSystemBasic
import MandelbrotArea.DiskSystemLayer
import MandelbrotArea.ReturnFrameOrbit
import MandelbrotArea.WindowTransferPolynomial

/-!
# Critical orbit points inside the physical disks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j l : ℕ} {x z : ℂ} {s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}
  {G : ℕ → ℂ → ℂ}

private lemma Legs.of_coords (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ)
    (p : i ≤ m) (d : z ∈ disk) (a : φ z ∈ interior (layer m x ψ φ s j)) :
    G i z ∈ interior (piece m x ψ φ s G i j) := by
  let U := disk ∩ φ ⁻¹' interior (layer m x ψ φ s j)
  have o : IsOpen U :=
    h.base.target.analytic.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_interior
  have open_image : IsOpen (G i '' U) := (v.chart i p).openImage _ o inter_subset_left
  have sub : U ⊆ coords m x ψ φ s j :=
    inter_subset_inter_right _ (preimage_mono interior_subset)
  exact interior_maximal (image_mono sub) open_image ⟨z,⟨d,a⟩,rfl⟩

/-- At positive residues the remaining return sends the marked point
to the next full-period mark. Residue zero uses the current mark. -/
public lemma Legs.orbit (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (p : i ≤ m) (q : l+1+j ≤ n) :
    (quad x)^[l*(m+1)+i] 0 ∈ interior (piece m x ψ φ s G i j) := by
  have h₀ := h.layer_mark w (i := l) (j := j) (by omega)
  have h₁ := h.layer_mark w q
  have early : (mark m l).eval x ∈ ψ '' disk :=
    image_mono b.inner_disk (h.early _ (by omega))
  have eq : physical m x ((mark m l).eval x) = (quad x)^[l*(m+1)] 0 := by
    rw [physical,eval_mark,mul_div_cancel_left₀ _ h.base.ne,Nat.mul_comm l,iterate_mul]
  rw [Nat.add_comm (l*(m+1)) i,iterate_add_apply,← eq]
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · obtain ⟨z,d,e⟩ := image_mono b.small_disk (h.collar early)
    have k := v.of_coords h p d (s := s) (j := j) (by rwa [e])
    rwa [v.first,Function.comp_apply,e] at k
  have inside : (quad x)^[i] (physical m x ((mark m l).eval x)) ∈ G i '' disk := by
    rw [v.range i hp p]
    exact mem_image_of_mem _ (mem_image_of_mem _ early)
  obtain ⟨z,d,e⟩ := inside
  have tail := v.lift i hp p z d
  rw [e,← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ m+1),
    physical,eval_mark,mul_div_cancel_left₀ _ h.base.ne,physical] at tail
  have t : φ z = (mark m (l+1)).eval x := by
    rw [eval_mark,iterate_succ_apply']
    exact (div_left_inj' h.base.ne).mp
      (tail.symm.trans (mul_div_cancel_left₀ _ h.base.ne).symm)
  rw [← e]
  exact v.of_coords h p d (by rwa [t])

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
