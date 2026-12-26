module

public import MandelbrotArea.DiskSystemBasic
import MandelbrotArea.DiskSystemLayer
import MandelbrotArea.CommonReturnModel

/-!
# The physical images of finite pullback layers

A positive residue is the corresponding forward image of the next
central layer. The central layer is symmetric, so taking the entire
inverse image of the first residue recovers it.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- At residue zero undo the normalization of the full layer. -/
public lemma Legs.start (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s) (j : ℕ) :
    piece m x ψ φ s G 0 j = physical m x '' layer m x ψ φ s j := by
  rw [piece,v.first,image_comp,coords,image_inter_preimage,
    inter_eq_self_of_subset_right (h.layer_target w j)]

/-- On a positive leg the endpoint coordinate is given by the full
return of any point in the central fiber. -/
private lemma Legs.endpoint (v : Legs m x ψ φ G) (h : Frame m x ψ φ)
    (p : 0 < i) (q : i ≤ m) (u : z ∈ disk)
    (e : G i z = (quad x)^[i] (physical m x y)) :
    normalized m x y = φ z := by
  have t := v.lift i p q z u
  rw [e,← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ m+1)] at t
  change (quad x)^[m+1] (y / dyn x m) = φ z / dyn x m at t
  rw [normalized,t,mul_div_cancel₀ _ h.ne]

/-- The positive residues arise from the next central layer. -/
public lemma Legs.piece_image (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ)
    (w : Slice b s) (p : 0 < i) (q : i ≤ m) (j : ℕ) :
    piece m x ψ φ s G i j = (quad x)^[i] '' piece m x ψ φ s G 0 (j+1) := by
  rw [v.start h w,layer]
  ext z
  constructor
  · rintro ⟨t,⟨u,b⟩,rfl⟩
    have a : G i t ∈ (quad x)^[i] '' (physical m x '' (ψ '' disk)) := by
      rw [← v.range i p q]
      exact mem_image_of_mem _ u
    obtain ⟨_,⟨y,l,rfl⟩,e⟩ := a
    refine ⟨_,⟨y,⟨l,?_⟩,rfl⟩,e⟩
    rw [mem_preimage,v.endpoint h.base p q u e.symm]
    exact b
  rintro ⟨_,⟨y,⟨l,b⟩,rfl⟩,rfl⟩
  have a : (quad x)^[i] (physical m x y) ∈ G i '' disk := by
    rw [v.range i p q]
    exact mem_image_of_mem _ (mem_image_of_mem _ l)
  obtain ⟨t,u,e⟩ := a
  refine ⟨t,⟨u,?_⟩,e⟩
  rw [mem_preimage,← v.endpoint h.base p q u e]
  exact b

/-- Every central pullback after the initial target contains both signs. -/
private lemma Legs.symmetric (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ)
    (w : Slice b s) (j : ℕ) :
    ∀ z ∈ piece m x ψ φ s G 0 (j+1), -z ∈ piece m x ψ φ s G 0 (j+1) := by
  rw [v.start h w,layer]
  rintro _ ⟨_,⟨⟨t,u,rfl⟩,b⟩,rfl⟩
  refine ⟨ψ (-t),⟨mem_image_of_mem _ (Charts.neg_mem u),?_⟩,?_⟩
  · rw [mem_preimage,h.base.equation _ (Charts.neg_mem u),neg_sq]
    rwa [mem_preimage,h.base.equation _ u] at b
  rw [h.base.odd u,physical,physical,neg_div]

/-- The full preimage of the first residue is the deeper central piece. -/
public lemma Legs.inverse (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (p : 0 < m) (j : ℕ) :
    quad x ⁻¹' piece m x ψ φ s G 1 j = piece m x ψ φ s G 0 (j+1) := by
  rw [v.piece_image h w one_pos p j,iterate_one]
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro z ⟨y,t,e⟩
  have a : z^2 = y^2 := add_right_cancel e.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with rfl|rfl
  · exact t
  exact v.symmetric h w j _ t

/-- Each subsequent step preserves depth, including the last step back
to the central residue. -/
public lemma Legs.forward (v : Legs m x ψ φ G) (h : Weak b m n x ψ φ) (w : Slice b s)
    (p : 0 < i) (q : i ≤ m) (j : ℕ) :
    quad x '' piece m x ψ φ s G i j = piece m x ψ φ s G ((i+1)%(m+1)) j := by
  rcases q.eq_or_lt with rfl|q
  · rw [Nat.mod_self,piece,piece,← image_comp]
    refine image_congr fun t u ↦ ?_
    rw [v.first,comp_apply,comp_apply]
    simpa using v.lift _ p le_rfl t u.1
  rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ q),v.piece_image h w p q.le j,
    v.piece_image h w (Nat.succ_pos i) q j,← image_comp]
  exact image_congr fun _ _ ↦ (iterate_succ_apply' _ _ _).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
