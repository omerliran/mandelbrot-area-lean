module

public import MandelbrotArea.ThetaGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quadratization without multiplicity

Separate the two signs of the integer coefficients. Both parts
are computed by finite register graphs, even on inputs for which
the original polynomial is nonzero.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open PolynomialGrid (evalZ)
open MvPolynomial

variable {α β : Type}

namespace Graph

@[expose] public def pow {f : (α → ℕ) → ℕ} (a : Graph f) (n : ℕ) :
    Graph (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n h => simp only [pow_succ]; exact h.mul a

variable {F : β → (α → ℕ) → ℕ}

@[expose] public def listSum (l : List β) (p : ∀ i, Graph (F i)) :
    Graph (fun x ↦ (l.map fun i ↦ F i x).sum) := by
  induction l with
  | nil => exact const 0
  | cons i l h => simp only [List.map_cons,List.sum_cons]; exact (p i).add h

@[expose] public def listProd (l : List β) (p : ∀ i, Graph (F i)) :
    Graph (fun x ↦ (l.map fun i ↦ F i x).prod) := by
  induction l with
  | nil => exact const 1
  | cons i l h => simp only [List.map_cons,List.prod_cons]; exact (p i).mul h

@[expose] public def sum (s : Finset β) (p : ∀ i, Graph (F i)) :
    Graph (fun x ↦ ∑ i ∈ s, F i x) := by
  simp_rw [← Finset.sum_map_toList]
  exact listSum _ p

@[expose] public def prod (s : Finset β) (p : ∀ i, Graph (F i)) :
    Graph (fun x ↦ ∏ i ∈ s, F i x) := by
  simp_rw [← Finset.prod_map_toList]
  exact listProd _ p

@[expose] public def part (p : MvPolynomial α ℤ) (a : ℤ → ℕ) (x : α → ℕ) : ℕ :=
  ∑ d ∈ p.support, a (p.coeff d) * ∏ i ∈ d.support, x i ^ d i

@[expose] public def evaluate (p : MvPolynomial α ℤ) (a : ℤ → ℕ) : Graph (part p a) :=
  sum p.support (fun d ↦ (const (a (p.coeff d))).mul
    (prod d.support (fun i ↦ (var i).pow (d i))))

@[expose] public def sides (p : MvPolynomial α ℤ) :
    Twin (part p Int.toNat) (part p (fun z ↦ (-z).toNat)) :=
  (evaluate p _).twin (evaluate p _)

public lemma zeros (p : MvPolynomial α ℤ) (x : α → ℕ) :
    part p Int.toNat x = part p (fun z ↦ (-z).toNat) x ↔ evalZ p x = 0 := by
  rw [← Int.natCast_inj,← sub_eq_zero,part,part,evalZ,eval_eq]
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul,Int.toNat_sub_toNat_neg]

public lemma valid_sides (p : MvPolynomial α ℤ) (x : α → ℕ) (y : Fin (sides p).size → ℕ) :
    valid (Sum.elim x y) (sides p).equal ↔ evalZ p x = 0 ∧ y = (sides p).values x := by
  rw [Twin.valid_equal,zeros]

end Graph

end
end MandelbrotArea.LatticeTheta
