module

public import MandelbrotArea.ThetaQuintic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integer descriptions of quadratic systems

A table consists of the dimension, number of equations, radix
and data word. Every equation is a pair of pairs. Register zero
reads the template argument, registers one through D read the
point, and higher indices give literal constants.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm (digit word)

variable {D : ℕ}

@[expose] public def Atom.index : Atom (Option (Fin D)) → ℕ
  | .inl none => 0
  | .inl (some i) => i.val+1
  | .inr k => D+1+k

@[expose] public def Gate.number (g : Gate (Option (Fin D))) :=
  Nat.pair (Nat.pair (Atom.index g.a) (Atom.index g.b))
    (Nat.pair (Atom.index g.c) (Atom.index g.d))

@[expose] public def fetch (D s : ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then s else if i ≤ D then x (i-1) else i-(D+1)

@[expose] public def instruction (D s : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  loss (fetch D s x j.unpair.1.unpair.1) (fetch D s x j.unpair.1.unpair.2)
    (fetch D s x j.unpair.2.unpair.1) (fetch D s x j.unpair.2.unpair.2)

public lemma fetch_index (s : ℕ) (x : ℕ → ℕ) (a : Atom (Option (Fin D))) :
    fetch D s x (Atom.index a) = Atom.read (put s (fun i : Fin D ↦ x i.val)) a := by
  rcases a with (_|i)|k
  · rfl
  · simp [fetch,Atom.index,Atom.read,put,show i.val+1 ≤ D from i.isLt]
  · simp [fetch,Atom.index,Atom.read,show ¬D+1+k ≤ D by omega]

public lemma instruction_number (s : ℕ) (x : ℕ → ℕ) (g : Gate (Option (Fin D))) :
    instruction D s x g.number = penalty (put s (fun i ↦ x i.val)) g := by
  simp only [instruction,Gate.number,Nat.unpair_pair,fetch_index,penalty]

@[expose] public def entry (l : List (Gate (Option (Fin D)))) (i : ℕ) :=
  (l[i]?.map Gate.number).getD 0

@[expose] public def radix (l : List (Gate (Option (Fin D)))) :=
  (Finset.range l.length).sup (entry l) + 1

@[expose] public def Template.seed (t : Template) :=
  Nat.pair (Nat.pair (2+t.m) t.tests.length)
    (Nat.pair (radix t.tests) (word (radix t.tests) t.tests.length (entry t.tests)))

@[expose] public def dim (s : ℕ) := s.unpair.1.unpair.1
@[expose] public def count (s : ℕ) := s.unpair.1.unpair.2
@[expose] public def base (s : ℕ) := s.unpair.2.unpair.1
@[expose] public def table (s : ℕ) := s.unpair.2.unpair.2

public lemma Template.dim_seed (t : Template) : dim t.seed = 2+t.m := by
  simp only [dim,seed,Nat.unpair_pair]

public lemma Template.count_seed (t : Template) : count t.seed = t.tests.length := by
  simp only [count,seed,Nat.unpair_pair]

public lemma Template.entry_seed (t : Template) (j : ℕ) (h : j < t.tests.length) :
    digit (base t.seed) (table t.seed) j = entry t.tests j := by
  simp only [base,table,seed,Nat.unpair_pair]
  refine word.read (Nat.succ_pos _) (fun i hi ↦ Nat.lt_succ_of_le ?_) j h
  exact Finset.le_sup (f:= entry t.tests) (Finset.mem_range.mpr hi)

public lemma run_list (s : ℕ) (x : ℕ → ℕ) (l : List (Gate (Option (Fin D)))) :
    (∑ j ∈ Finset.range l.length, instruction D s x (entry l j)) =
    energy (put s (fun i ↦ x i.val)) l := by
  induction l with
  | nil => simp [energy]
  | cons g l h =>
    rw [List.length_cons,Finset.sum_range_succ',add_comm]
    have e (j) : entry (g :: l) (j+1) = entry l j := by simp [entry]
    simp only [e,h,show entry (g :: l) 0 = g.number from rfl,instruction_number]
    rfl

@[expose] public def run (s : ℕ) (x : ℕ → ℕ) :=
  ∑ j ∈ Finset.range (count s), instruction (dim s) s x (digit (base s) (table s) j)

public lemma Template.run_seed (t : Template) (x : ℕ → ℕ) :
    run t.seed x = energy (put t.seed (fun i ↦ x i.val)) t.tests := by
  rw [run,t.dim_seed,t.count_seed,← run_list]
  exact Finset.sum_congr rfl fun i h ↦ congrArg (instruction _ _ _) (t.entry_seed i
    (Finset.mem_range.mp h))

end
end MandelbrotArea.LatticeTheta
