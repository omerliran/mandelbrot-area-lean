module

public import MandelbrotArea.FiniteExteriorBasic
import MandelbrotArea.DiskSystemPiece
import MandelbrotArea.PrimaryLiftCount

/-!
# One step on the finite primary disks

The central disk gains one depth under pullback. Its image is the full
first residue by the leg formula. Every quadratic fiber consists of
a point and its negative, which recovers the other inverse disks.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i k : ℕ} {x : ℂ} {r s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}

public theorem MarkedBlock.forward_hole (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (u : ℕ) :
    quad x '' hole m x ψ φ s G k (u+1) i = hole m x ψ φ s G k u ((i+1)%(m+1)) := by
  unfold hole
  rw [turns_step a h.pos,← Nat.add_assoc]
  rcases Nat.eq_zero_or_pos i with rfl|p
  · rw [ite_eq_left rfl,show (0+1)%(m+1) = 1 from Nat.mod_eq_of_lt (Nat.succ_lt_succ h.pos),
      h.block.legs.piece_image h.block.frame h.block.slice one_pos h.pos,iterate_one]
  rw [ite_eq_right p.ne',Nat.add_zero,h.block.legs.forward h.block.frame h.block.slice p a]

public theorem MarkedBlock.pull_hole (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (u : ℕ) :
    quad x ⁻¹' hole m x ψ φ s G k u ((i+1)%(m+1)) =
      hole m x ψ φ s G k (u+1) i ∪ Neg.neg ⁻¹' hole m x ψ φ s G k (u+1) i := by
  rw [← h.forward_hole a u]
  ext z
  constructor
  · rintro ⟨y,hy,e⟩
    have sq : z^2 = y^2 := add_right_cancel e.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with rfl|rfl
    · exact Or.inl hy
    exact Or.inr (by rwa [mem_preimage,neg_neg])
  rintro (hz|hz)
  · exact ⟨z,hz,rfl⟩
  exact ⟨-z,hz,by rw [quad,quad,neg_sq]⟩

public theorem MarkedBlock.pull_central (h : MarkedBlock r b m n x ψ φ s G k P) (u : ℕ) :
    quad x ⁻¹' hole m x ψ φ s G k u 1 = hole m x ψ φ s G k (u+1) 0 := by
  unfold hole
  rw [turns_step (Nat.zero_le m) h.pos,ite_eq_left rfl,Nat.mod_eq_of_lt (Nat.succ_lt_succ h.pos),
    ← Nat.add_assoc,h.block.legs.inverse h.block.frame h.block.slice h.pos]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
