module

public import MandelbrotArea.SingleSyntax
public import MandelbrotArea.SharpMachine
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Encoding natural registers by four integer coordinates
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

open LatticeTheta
variable {α : Type}


public abbrev Fields (α : Type) := α × Fin 4
public abbrev PolynomialForm (α : Type) := Formula (Option (Fields α))

@[expose] public def square (a : Formula α) := a.mul a

public lemma square_eval (a : Formula α) (x : α → ℝ) :
    (square a).eval x = a.eval x ^ 2 := by rw [square,Formula.eval,sq]

@[expose] public def total (z : Fields α → ℤ) (i : α) :=
  (z (i,0)).natAbs^2 + (z (i,1)).natAbs^2 + (z (i,2)).natAbs^2 + (z (i,3)).natAbs^2

@[expose] public def entry (i : α) : PolynomialForm α :=
  let x := fun j : Fin 4 ↦ square (Formula.var (some (i,j)))
  (((x 0).add (x 1)).add (x 2)).add (x 3)

public lemma total_eval (z : Fields α → ℤ) (s : ℝ) (i : α) :
    (entry i).eval (point s z) = (total z i:ℝ) := by
  simp only [entry,Formula.eval,square_eval,point,total]
  have h (a : ℤ) : (a:ℝ)^2 = (↑(a.natAbs^2:ℕ):ℝ) := by
    rw [← Int.cast_pow,← Int.natAbs_sq,Int.cast_pow,Int.cast_natCast,Nat.cast_pow]
  simp only [Nat.cast_add,h]

public theorem total_surj (v : α → ℕ) :
    ∃ z : Fields α → ℕ, total (fun i ↦ (z i:ℤ)) = v := by
  choose a b c d h using fun i ↦ Nat.sum_four_squares (v i)
  refine ⟨fun y ↦ ![a y.1,b y.1,c y.1,d y.1] y.2,?_⟩
  funext i
  exact h i

@[expose] public def readAtom (j : Atom α) : PolynomialForm α :=
  Sum.elim entry Formula.const j

public lemma readAtom_eval (z : Fields α → ℤ) (s : ℝ) (j : Atom α) :
    (readAtom j).eval (point s z) = (Atom.read (total z) j:ℝ) := by
  cases j with
  | inl i => exact total_eval z s i
  | inr n => rfl

end Single

end
end MandelbrotArea.Sharp
