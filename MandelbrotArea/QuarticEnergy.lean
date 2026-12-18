module

public import MandelbrotArea.QuarticErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sum of squared quadratic residuals on twice the registers plus two

The old energy is tested at a rescaled copy. Constant arguments and the
common seed are multiplied by v directly. The auxiliary equations force
the scaled values, and control the size of every rejected assignment.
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

@[expose] public def readV (v s : ℕ) (Y : Fin D → ℕ) : Atom (Option (Fin D)) → ℕ
  | .inl none => v*s
  | .inl (some i) => Y i
  | .inr a => v*a

public lemma readV_mul (a : Atom (Option (Fin D))) (h : ∀ i, Y i = v*X i) :
    readV v s Y a = v*read (put s X) a := by
  rcases a with (_|i)|k
  · rfl
  · exact h i
  · rfl

@[expose] public def cost (v s : ℕ) (X Y : Fin D → ℕ) (g : Gate (Option (Fin D))) :=
  loss (readV v s Y g.a) (readV v s Y g.b) (readV v s Y g.c) (read (put s X) g.d)

@[expose] public def scaled (v s : ℕ) (X Y : Fin D → ℕ) (l : List (Gate (Option (Fin D)))) :=
  (l.map (cost v s X Y)).sum

public lemma cost_near (g : Gate (Option (Fin D))) (h : ∀ i, Y i = v*X i)
    (a : cost v s X Y g ≤ E) (p : E < v) : Gate.ok (put s X) g := by
  unfold cost at a
  simp only [readV_mul _ h] at a
  have e := near_of_loss a
  rw [← mul_add,mul_assoc v,mul_comm v (_+_),mul_comm v (_*_)] at e
  exact e.cancel p

public theorem exact_tests (h : ∀ i, Y i = v*X i)
    (a : scaled v s X Y l ≤ E) (p : E < v) : valid (put s X) l := by
  intro g u
  exact cost_near g h ((List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
    (List.mem_map_of_mem (f:=cost v s X Y) u)).trans a) p

public theorem scaled_zero (h : ∀ i, Y i = v*X i) (a : valid (put s X) l) :
    scaled v s X Y l = 0 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    obtain ⟨e,u⟩ := (valid_cons _ _ _).mp a
    unfold Gate.ok at e
    change cost v s X Y g + scaled v s X Y l = 0
    rw [ih u,add_zero,cost,loss_zero,readV_mul _ h,readV_mul _ h,readV_mul _ h,
      ← mul_add,e,mul_assoc]

@[expose] public def B (X : Fin D → ℕ) := 1 + ∑ i, X i

@[expose] public def YB (v : ℕ) (Y : Fin D → ℕ) := v + ∑ i, Y i

@[expose] public def main (b a v u : ℕ) :=
  loss v 0 b b + loss u 0 v v + loss (v*a) 0 u b + loss u 0 b a

@[expose] public def pair (v u x y : ℕ) :=
  loss y 0 v x + loss (v*y) 0 u x

@[expose] public def total (v u s : ℕ) (X Y : Fin D → ℕ) (l : List (Gate (Option (Fin D)))) :=
  main (B X) (YB v Y) v u + (∑ i, pair v u (X i) (Y i)) + scaled v s X Y l

public theorem certified (g : v = B X * B X) (a : u = v*v)
    (h : ∀ i, Y i = v*X i) (r : valid (put s X) l) : total v u s X Y l = 0 := by
  have m : YB v Y = v*B X := by simp only [YB,B,h,Finset.mul_sum,mul_add,mul_one]
  rw [total,scaled_zero h r,add_zero,Nat.add_eq_zero_iff]
  constructor
  · rw [m]
    simp only [main,Nat.add_eq_zero_iff,loss_zero,add_zero,a,g]
    exact ⟨⟨⟨trivial,trivial⟩,by ring⟩,by ring⟩
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp only [pair,Nat.add_eq_zero_iff,loss_zero,add_zero,h,a,mul_assoc,and_self]

end
end MandelbrotArea.LatticeTheta.Quartic
