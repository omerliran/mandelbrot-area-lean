module

public import MandelbrotArea.CircuitPrograms
public import MandelbrotArea.HornMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The integer polynomials for the two area calculations

These are particular terms in MvPolynomial. No choice of a
Diophantine representation is made.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open ArithmeticTerm
open Value (var const)

namespace Program

variable {d : ℕ → ℕ}

@[expose] public def slots (p : Program d) : Test (Slots d) := by
  let w := var (Sum.inr 0 : Fin 3 ⊕ Fin 1)
  let v (i : Fin 3) := var (Sum.inl i : Fin 3 ⊕ Fin 1)
  let q := exponential (const 4) ((v 0).add (const 1)) ((v 2).add (const 1))
  let t := (p.test (v 0) w).and (((v 1).lt w).and q)
  refine (t.one ?_).congr ?_
  · intro x a b r s; exact r.1.trans s.1.symm
  · intro x
    change (∃ a, a = d (x 0) ∧ x 1 < a ∧ 2 ≤ (4:ℕ) ∧ x 2 + 1 = 4^(x 0+1)) ↔ _
    simp [Slots]

public lemma size_one {α : Type} {R : (α ⊕ Fin 1 → ℕ) → Prop} (p : Test R)
    (f : ∀ x u v, R (Sum.elim x (fun _ ↦ u)) → R (Sum.elim x (fun _ ↦ v)) → u=v) :
    (p.one f).size = 1+p.size := rfl

public theorem slots_count (p : Program d) : p.slots.size = p.size + 63 := by
  unfold slots
  dsimp only
  erw [size_congr,size_one]
  simp only [size_and,size_lt,Program.count,count_exponential]
  omega

@[expose] public def code (p : Program d) : PolynomialGrid.Data d :=
  ⟨p.slots.size,p.slots.cost,fun x ↦ ⟨p.slots.spec x,p.slots.unique x⟩⟩

end Program

@[expose] public def fromTerm {d : ℕ → ℕ} (t : Term d) :=
  (Program.compile t.eliminate).code

/-- Positive increments of the certified attracting area. -/
@[expose] public def inside := fromTerm gain_inside

/-- Positive increments of the certified escaped area. -/
@[expose] public def outside := fromTerm gain_outside

public theorem size_from_term {d : ℕ → ℕ} (t : Term d) :
    (fromTerm t).m = (Program.compile t.eliminate).size + 63 :=
  Program.slots_count _

public theorem made_unique {d : ℕ → ℕ} (t : Term d) :
    Codes (fromTerm t).p d := (fromTerm t).spec

public theorem nonnegative {d : ℕ → ℕ} (t : Term d) (x) :
    0 ≤ evalZ (fromTerm t).p x :=
  (Program.compile t.eliminate).slots.nonneg x

end
end MandelbrotArea.Circuit
