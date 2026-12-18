module

public import MandelbrotArea.QuarticEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rigidity for the augmented system

If the sum of registers plus one exceeds four times the energy,
every test succeeds and the two extra scales and all copies match.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

variable {X Y : Fin D → ℕ} {l : List (Gate (Option (Fin D)))} {t : Template}

public structure Budget (v u E : ℕ) (X Y : Fin D → ℕ) : Prop where
  low : Near E v (B X * B X)
  high : Near E u (v*v)
  link : Near E (v*YB v Y) (u*B X)
  check : Near E u (B X*YB v Y)
  plain : ∀ i, Near E (Y i) (v*X i)
  scaled : ∀ i, Near E (v*Y i) (u*X i)

public lemma budget (a : total v u s X Y l ≤ E) : Budget v u E X Y := by
  unfold total main at a
  have z {i j k : ℕ} (h : loss i 0 j k ≤ E) : Near E i (j*k) := by
    simpa only [add_zero] using near_of_loss h
  have r (i) : pair v u (X i) (Y i) ≤ E :=
    (Finset.single_le_sum (f:=fun j ↦ pair v u (X j) (Y j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (by omega)
  refine ⟨z (by omega),z (by omega),z (by omega),z (by omega),fun i ↦ z ?_,fun i ↦ z ?_⟩ <;>
    have h := r i <;> unfold pair at h <;> omega

public lemma low_bound (X : Fin D → ℕ) (i) : X i ≤ B X :=
  (Finset.single_le_sum (f:=X) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_left _ _)

@[expose] public def Exact (v u s : ℕ) (X Y : Fin D → ℕ) (l : List (Gate (Option (Fin D)))) :=
  v = B X * B X ∧ u = v*v ∧ (∀ i, Y i = v*X i) ∧ valid (put s X) l

public theorem rigid (a : total v u s X Y l ≤ E) (p : 4*E < B X) : Exact v u s X Y l := by
  have h := budget a
  have c (i) : Y i = v*X i := exact_copy h.low p h.high (low_bound X i) (h.scaled i)
  have m : YB v Y = v*B X := by simp only [YB,B,c,Finset.mul_sum,mul_add,mul_one]
  have e := h.link
  have k := h.check
  rw [m] at e k
  obtain ⟨r,w⟩ := exact_scales h.low p e k
  exact ⟨r,w,c,exact_tests c (show scaled v s X Y l ≤ E by unfold total at a; omega)
    (by have := margin h.low p; omega)⟩

public lemma zero_iff : total v u s X Y l = 0 ↔ Exact v u s X Y l :=
  ⟨fun a ↦ rigid a.le (by unfold B; omega),fun h ↦ certified h.1 h.2.1 h.2.2.1 h.2.2.2⟩

public theorem invalid (a : total v u s X Y l = E) (h : E ≠ 0) : B X ≤ 4*E := by
  by_contra! p
  exact h (a.symm.trans (zero_iff.mpr (rigid a.le p)))

end
end MandelbrotArea.LatticeTheta.Quartic
