module

public import MandelbrotArea.BinaryFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Arithmetic expressions with no bitwise operations

Use the mask formula to remove binary conjunction from every packed
program. Only natural constants, input, addition, truncated subtraction,
multiplication, integer division and variable exponentiation remain.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

public inductive Formula : (ℕ → ℕ) → Type
  | input : Formula (fun n ↦ n)
  | const (a : ℕ) : Formula (fun _ ↦ a)
  | add {f g} : Formula f → Formula g → Formula (fun n ↦ f n + g n)
  | sub {f g} : Formula f → Formula g → Formula (fun n ↦ f n - g n)
  | mul {f g} : Formula f → Formula g → Formula (fun n ↦ f n * g n)
  | div {f g} : Formula f → Formula g → Formula (fun n ↦ f n / g n)
  | pow {f g} : Formula f → Formula g → Formula (fun n ↦ f n ^ g n)

namespace Formula

variable {f g : ℕ → ℕ}

@[expose] public noncomputable def mod (h : Formula f) (k : Formula g) : Formula (fun n ↦ f n % g n) := by
  have e (n : ℕ) : f n - g n * (f n / g n) = f n % g n := by
    have := Nat.mod_add_div (f n) (g n)
    omega
  simp_rw [← e]
  exact h.sub (k.mul (h.div k))

@[expose] public noncomputable def band (a : Formula f) (b : Formula g) : Formula (fun n ↦ f n &&& g n) := by
  have i := const 1
  have t := const 2
  have u := ((t.pow ((a.add b).add i)).sub i).sub a
  have B := t.pow (a.add i)
  have m := t.pow ((a.add a).add i)
  have c := i.add B
  have x := ((((i.add c).pow a).mul (t.pow u)).pow m).add (c.add i)
  have y := (((i.add x).pow a).mul (t.pow u)).add i
  have j := ((((i.add (x.mul y)).pow a).mul ((i.add y).pow u)).div (y.pow b)).mod y
  simp_rw [← Binary.mask_eq]
  exact (((j.pow m).mod ((x.pow m).sub c)).mod (t.mul m)).div B

end Formula

@[expose] public noncomputable def Term.eliminate {f : ℕ → ℕ} (p : Term f) : Formula f := by
  induction p with
  | input => exact .input
  | const a => exact .const _
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j
  | div _ _ i j => exact i.div j
  | pow _ _ i j => exact i.pow j
  | band _ _ i j => exact i.band j

end MandelbrotArea.ArithmeticTerm
