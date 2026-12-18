/-
Adapted from OpenAI's Single-fold Diophantine representations,
lean/OAI/NumberTheory/SingleFold/Model.lean (Apache 2.0).
See LICENSE and SOURCE.md in this directory. Modified imports, module
boundaries and proof scripts for the Lean 4.35 port.
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.NumberTheory.Height.Northcott
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ModCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false

namespace OAI

namespace SingleFold

/-- Evaluation over the integers of an integer polynomial at natural inputs. -/
noncomputable def evalNat {n m : ℕ} (P : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (a : Fin n → ℕ) (w : Fin m → ℕ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun i => (a i : ℤ)) (fun j => (w j : ℤ))) P

/-- Exact existence on members, no witness on nonmembers, and uniqueness of the
whole witness on every input. No coordinates are hidden outside `w`. -/
def Represents {n m : ℕ} (P : MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (S : Set (Fin n → ℕ)) : Prop :=
  ∀ a, (a ∈ S ↔ ∃ w, evalNat P a w = 0) ∧
    ∀ w v, evalNat P a w = 0 → evalNat P a v = 0 → w = v

/-- Single-fold representation with positive input and witness lengths. -/
def MainStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (S : Set (Fin n → ℕ)), REPred (fun a => a ∈ S) →
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ P : MvPolynomial (Fin n ⊕ Fin m) ℤ, Represents P S

end SingleFold

end OAI
