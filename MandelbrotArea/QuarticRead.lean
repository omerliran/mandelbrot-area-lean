module

public import MandelbrotArea.QuarticLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reading the quartic system from integer digits

The same encoded list of gates is used at both scales. The scaled
operands use registers in the second half and the first scale v.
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

variable {z' : Fin (size D) → ℕ} {f : ℕ → ℕ} {d : ℕ → ℕ → ℕ}

@[expose] public def digits (D : ℕ) (x : ℕ → ℕ) (i : Fin (size D)) := x i.val

@[expose] public def readCopy (D s : ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then x (D+D)*s else if i ≤ D then x (D+(i-1)) else x (D+D)*(i-(D+1))

@[expose] public def test (D s : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  loss (readCopy D s x j.unpair.1.unpair.1) (readCopy D s x j.unpair.1.unpair.2)
    (readCopy D s x j.unpair.2.unpair.1) (fetch D s x j.unpair.2.unpair.2)

@[expose] public def compute (D s : ℕ) (x : ℕ → ℕ) :=
  let v := x (D+D)
  let u := x (D+D+1)
  main (1 + ∑ i ∈ Finset.range D, x i) (v + ∑ i ∈ Finset.range D, x (D+i)) v u +
    (∑ i ∈ Finset.range D, pair v u (x i) (x (D+i))) +
    ∑ j ∈ Finset.range (count s), test D s x (digit (base s) (table s) j)

public lemma left_read (D : ℕ) (x : ℕ → ℕ) (i : Fin D) :
    left (digits D x) i = x i.val := rfl

public lemma right_read (D : ℕ) (x : ℕ → ℕ) (i : Fin D) :
    right (digits D x) i = x (D+i.val) := rfl

public lemma V_read (D : ℕ) (x : ℕ → ℕ) : V (digits D x) = x (D+D) := rfl

public lemma U_read (D : ℕ) (x : ℕ → ℕ) : U (digits D x) = x (D+D+1) := by
  change x (D+(D+1)) = _
  rw [← Nat.add_assoc]

public lemma read_copy (s : ℕ) (x : ℕ → ℕ) (a : Atom (Option (Fin D))) :
    readCopy D s x (Atom.index a) = readV (V (digits D x)) s (right (digits D x)) a := by
  rcases a with (_|i)|k
  · rfl
  · simp [readCopy,Atom.index,readV,right_read,show i.val+1 ≤ D from i.isLt]
  · simp [readCopy,Atom.index,readV,V_read,show ¬D+1+k ≤ D by omega]

public lemma test_number (s : ℕ) (x : ℕ → ℕ) (g : Gate (Option (Fin D))) :
    test D s x g.number =
      cost (V (digits D x)) s (left (digits D x)) (right (digits D x)) g := by
  simp only [test,Gate.number,Nat.unpair_pair,read_copy,fetch_index,cost]
  rfl

public lemma instructions (s : ℕ) (x : ℕ → ℕ) (l : List (Gate (Option (Fin D)))) :
    (∑ j ∈ Finset.range l.length, test D s x (entry l j)) =
    scaled (V (digits D x)) s (left (digits D x)) (right (digits D x)) l := by
  induction l with
  | nil => simp [scaled]
  | cons g l h =>
    rw [List.length_cons,Finset.sum_range_succ',add_comm]
    have e (j) : entry (g :: l) (j+1) = entry l j := by simp [entry]
    simp only [e,h,show entry (g :: l) 0 = g.number from rfl,test_number]
    rfl

public theorem read_seed (t : Template) (x : ℕ → ℕ) :
    compute (dim t.seed) t.seed x = residual t.seed t.tests (digits (2+t.m) x) := by
  rw [t.dim_seed,compute,residual,total,B,YB,← instructions]
  have f : ∑ i : Fin (2+t.m), x ((2+t.m)+i.val) =
      ∑ i ∈ Finset.range (2+t.m), x ((2+t.m)+i) := Fin.sum_univ_eq_sum_range
        (fun i ↦ x ((2+t.m)+i)) _
  simp only [V_read,U_read,left_read,right_read,f,Fin.sum_univ_eq_sum_range,t.count_seed]
  congr 1
  · exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range
      (fun i ↦ pair (x (2+t.m+(2+t.m))) (x (2+t.m+(2+t.m)+1)) (x i) (x (2+t.m+i))) _).symm
  exact Finset.sum_congr rfl fun i h ↦ congrArg (test (2+t.m) t.seed x) (t.entry_seed i
    (Finset.mem_range.mp h))

end
end MandelbrotArea.LatticeTheta.Quartic
