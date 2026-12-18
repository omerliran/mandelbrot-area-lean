module

public import MandelbrotArea.QuadraticRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quantitative quadratic reduction of a polynomial zero test
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open LatticeTheta
open LatticeTheta.Quartic (left right V U residual lift lift_ok lift_iff)
open PolynomialGrid (evalZ)
open Circuit.Test (first last)
namespace Register

variable {α : Type} {n : ℕ} (p : MvPolynomial α ℤ) (j : α ≃ Fin n)

@[expose] public def width (p : MvPolynomial α ℤ) (n : ℕ) := n+(Graph.sides p).size

@[expose] public def pos (p : MvPolynomial α ℤ) (j : α ≃ Fin n) :
    (α ⊕ Fin (Graph.sides p).size) ≃ Fin (width p n) :=
  (Equiv.sumCongr j (Equiv.refl _)).trans finSumFinEquiv

@[expose] public def gates (p : MvPolynomial α ℤ) (j : α ≃ Fin n) :=
  (Graph.sides p).equal.map (Gate.map (some ∘ pos p j))

@[expose] public def rows (p : MvPolynomial α ℤ) (j : α ≃ Fin n) :=
  system 0 (gates p j)

public abbrev Dim (p : MvPolynomial α ℤ) (n : ℕ) := Fin (Quartic.size (width p n))

@[expose] public def loc (i : α) : Dim p n :=
  first (n:=width p n + 2) (pos p j (.inl i))

@[expose] public def write (x : α → ℕ) : Dim p n → ℕ :=
  lift (Sum.elim x ((Graph.sides p).values x) ∘ (pos p j).symm)

@[expose] public def read (u : Dim p n → ℕ) (i : α) : ℕ := u (loc p j i)

public theorem inverse (x : α → ℕ) : read p j (write p j x) = x := by
  funext i
  change left (write p j x) (pos p j (.inl i)) = _
  rw [write, Quartic.left_lift,comp_apply,Equiv.symm_apply_apply]
  rfl

public theorem spec (u : Dim p n → ℕ) :
    (∀ i, (rows p j).diff u i = 0) ↔
      evalZ p (read p j u) = 0 ∧ write p j (read p j u) = u := by
  rw [Tests.zero,lift_iff,gates,valid_map]
  let z (i : Fin (Graph.sides p).size) := left u (pos p j (.inr i))
  have e : put 0 (left u) ∘ (some ∘ pos p j) = Sum.elim (read p j u) z := by
    funext i
    cases i <;> rfl
  rw [e,Graph.valid_sides]
  constructor
  · rintro ⟨⟨h,b⟩,a⟩
    refine ⟨h,?_⟩
    unfold write
    rw [← b,← e]
    convert a using 1
    congr 1
    funext i
    simp [put]
  · rintro ⟨h,b⟩
    have k := congrArg (fun w ↦ left w) b
    simp only [write,Quartic.left_lift] at k
    refine ⟨⟨h,funext fun i ↦ ?_⟩,?_⟩
    · unfold z
      rw [← k,comp_apply,Equiv.symm_apply_apply]
      rfl
    · rwa [← k]

public theorem controlled :
    Bounded (rows p j).diff ((5*(rows p j).rows.length)^4) 8 := by
  intro u e
  rw [Tests.zero] at e
  have d := Quartic.budget_box (Quartic.budget (le_refl (residual 0 (gates p j) u)))
    (Quartic.invalid rfl e) (Nat.pos_of_ne_zero e)
  have b := (rows p j).budget u
  intro i
  have y : u i < (5*residual 0 (gates p j) u)^4 :=
    Quartic.all_slots (G:=fun x ↦ x < (5*residual 0 (gates p j) u)^4) u
      (fun k ↦ (d.2.2 k).1) (fun k ↦ (d.2.2 k).2) d.1 d.2.1 i
  apply le_trans (show u i + 1 ≤ _ from y)
  convert Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 b) 4 using 1
  ring

end Register

end
end MandelbrotArea.Factors
