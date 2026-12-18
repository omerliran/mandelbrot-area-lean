module

public import MandelbrotArea.LatticeWeights
public import MandelbrotArea.ConsecutivePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Explicit single-witness polynomial circuits

A circuit carries an integer polynomial with nonnegative values on
the natural lattice, alongside its exact variable count. Composition
uses addition of costs, so no extra squaring is required.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

/-- A test with exactly one auxiliary assignment on success and none otherwise. -/
public structure Test {α : Type} (R : (α → ℕ) → Prop) where
  size : ℕ
  cost : MvPolynomial (α ⊕ Fin size) ℤ
  nonneg : ∀ v, 0 ≤ evalZ cost v
  spec : ∀ x, R x ↔ ∃ w, evalZ cost (Sum.elim x w) = 0
  unique : ∀ x u v, evalZ cost (Sum.elim x u) = 0 → evalZ cost (Sum.elim x v) = 0 → u=v

variable {α β : Type} {R T : (α → ℕ) → Prop}

public lemma renamed (p : MvPolynomial α ℤ) (i : α → β) (x : β → ℕ) :
    evalZ (rename i p) x = evalZ p (x ∘ i) := by
  simp [evalZ,eval_rename,comp_def]

namespace Test

@[expose] public def congr (p : Test R) (h : ∀ x, R x ↔ T x) : Test T where
  size := p.size
  cost := p.cost
  nonneg := p.nonneg
  spec x := (h x).symm.trans (p.spec x)
  unique := p.unique

@[expose] public def renameInputs (p : Test R) (i : α → β) :
    Test (fun x ↦ R (x ∘ i)) where
  size := p.size
  cost := rename (Sum.map i id) p.cost
  nonneg x := by rw [renamed]; exact p.nonneg _
  spec x := by
    have t (w : Fin p.size → ℕ) : Sum.elim x w ∘ Sum.map i id = Sum.elim (x ∘ i) w := by
      funext j; cases j <;> rfl
    simp_rw [renamed,t]
    exact p.spec _
  unique x u v := by
    have t (w : Fin p.size → ℕ) : Sum.elim x w ∘ Sum.map i id = Sum.elim (x ∘ i) w := by
      funext j; cases j <;> rfl
    rw [renamed,renamed,t,t]
    exact p.unique _ _ _

variable {m n : ℕ}

@[expose] public def first (i : Fin m) : Fin (m+n) := finSumFinEquiv (.inl i)
@[expose] public def last (i : Fin n) : Fin (m+n) := finSumFinEquiv (.inr i)
@[expose] public def join (x : Fin m → ℕ) (w : Fin n → ℕ) : Fin (m+n) → ℕ :=
  Sum.elim x w ∘ finSumFinEquiv.symm

@[simp] public lemma join_first (x : Fin m → ℕ) (w : Fin n → ℕ) :
    join x w ∘ first = x := by
  funext i
  simp [join,first]

@[simp] public lemma join_last (x : Fin m → ℕ) (w : Fin n → ℕ) :
    join x w ∘ last = w := by
  funext i
  simp [join,last]

public lemma joined {x y : Fin (m+n) → ℕ} (l : x ∘ first (m:=m) (n:=n) = y ∘ first)
    (r : x ∘ last (m:=m) (n:=n) = y ∘ last) : x=y := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => exact congrFun l j
  | inr j => exact congrFun r j

public lemma restrictCost (q : MvPolynomial (α ⊕ Fin m) ℤ)
    (i : Fin m → Fin n) (x : α → ℕ) (w : Fin n → ℕ) :
    evalZ (rename (Sum.map id i) q) (Sum.elim x w) = evalZ q (Sum.elim x (w ∘ i)) := by
  rw [renamed,show Sum.elim x w ∘ Sum.map id i = Sum.elim x (w ∘ i) from
    funext fun j ↦ by cases j <;> rfl]

@[expose] public def and (p : Test R) (q : Test T) : Test (fun x ↦ R x ∧ T x) := by
  let g : MvPolynomial (α ⊕ Fin (p.size+q.size)) ℤ :=
    rename (Sum.map id first) p.cost + rename (Sum.map id last) q.cost
  have r (x w) : evalZ g (Sum.elim x w) = 0 ↔
      evalZ p.cost (Sum.elim x (w ∘ first)) = 0 ∧
      evalZ q.cost (Sum.elim x (w ∘ last)) = 0 := by
    have e : evalZ g (Sum.elim x w) = evalZ p.cost (Sum.elim x (w ∘ first)) +
        evalZ q.cost (Sum.elim x (w ∘ last)) := by
      rw [← restrictCost,← restrictCost]
      exact map_add _ _ _
    rw [e]
    exact add_eq_zero_iff_of_nonneg (p.nonneg _) (q.nonneg _)
  refine ⟨p.size+q.size,g,?_,?_,?_⟩
  · intro v
    unfold g evalZ
    rw [map_add,eval_rename,eval_rename]
    exact add_nonneg (p.nonneg _) (q.nonneg _)
  · intro x
    simp_rw [r,p.spec x,q.spec x]
    constructor
    · rintro ⟨⟨u,a⟩,⟨v,b⟩⟩
      exact ⟨join u v,by rw [join_first,join_last]; exact ⟨a,b⟩⟩
    · rintro ⟨w,a,b⟩
      exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  · intro x u v a b
    rw [r] at a b
    exact joined (p.unique x _ _ a.1 b.1) (q.unique x _ _ a.2 b.2)

end Test

end
end MandelbrotArea.Circuit
