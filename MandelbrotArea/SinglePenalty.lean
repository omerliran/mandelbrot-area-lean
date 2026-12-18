module

public import MandelbrotArea.SingleSquares
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An exact penalty for failure of a gate on the integer lattice
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

open LatticeTheta
variable {α : Type}



@[expose] public def violation (g : Gate α) : PolynomialForm α :=
  square (((readAtom g.a).add (readAtom g.b)).sub
    ((readAtom g.c).mul (readAtom g.d)))

@[expose] public def penalty : List (Gate α) → PolynomialForm α
  | [] => .const 0
  | g :: l => (violation g).add (penalty l)

variable {z : Fields α → ℤ} {s : ℝ} {g : Gate α} {l : List (Gate α)}

public lemma check_gate (s : ℝ) (z : Fields α → ℤ) (g : Gate α) :
    ((violation g).eval (point s z) = 0 ∧ Gate.ok (total z) g) ∨
      1 ≤ (violation g).eval (point s z) := by
  let u := Atom.read (total z) g.a + Atom.read (total z) g.b
  let v := Atom.read (total z) g.c * Atom.read (total z) g.d
  have e : (violation g).eval (point s z) = ((u:ℝ)-v)^2 := by
    rw [violation,square_eval]
    simp only [Formula.eval,readAtom_eval,u,v,Nat.cast_add,Nat.cast_mul]
  rw [e]
  rcases lt_trichotomy u v with h|h|h
  · right
    have k : (u:ℝ)+1 ≤ v := by exact_mod_cast h
    nlinarith
  · exact Or.inl ⟨by rw [h,sub_self];norm_num,h⟩
  right
  have k : (v:ℝ)+1 ≤ u := by exact_mod_cast h
  nlinarith

public lemma penalty_zero (t : valid (total z) l) (s : ℝ) :
    (penalty l).eval (point s z) = 0 := by
  induction l with
  | nil => simp [penalty,Formula.eval]
  | cons g l ih =>
    have e := t g (by simp)
    have k := ih (fun a h ↦ t a (List.mem_cons_of_mem _ h))
    rw [penalty,Formula.eval,k,add_zero,violation,square_eval]
    simp only [Formula.eval,readAtom_eval,← Nat.cast_add,← Nat.cast_mul]
    rw [show Atom.read (total z) g.a + Atom.read (total z) g.b =
      Atom.read (total z) g.c * Atom.read (total z) g.d from e]
    norm_num

public theorem check_list (s : ℝ) (z : Fields α → ℤ) (l : List (Gate α)) :
    ((penalty l).eval (point s z) = 0 ∧ valid (total z) l) ∨
      1 ≤ (penalty l).eval (point s z) := by
  induction l with
  | nil => left;simp [valid,penalty,Formula.eval]
  | cons g l ih =>
    rw [penalty,Formula.eval]
    rcases check_gate s z g with ⟨h,p⟩|h <;> rcases ih with ⟨k,q⟩|k
    · refine Or.inl ⟨by rw [h,k,zero_add],?_⟩
      intro i o
      rcases List.mem_cons.mp o with rfl|a
      · exact p
      exact q i a
    all_goals right;linarith

end Single

end
end MandelbrotArea.Sharp
