module

public import MandelbrotArea.CircuitPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The fixed cutoff as a 46-variable circuit

There are two six-coordinate frames, fifteen local witnesses in
each frame, and four variables to record the slacks.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open Value (var const)

variable {α : Type}

@[expose] public def triplet (i : Fin 6 → α) :
    Test (fun z ↦ Triplet (z ∘ i)) := by
  let w (j) := var (i j)
  exact ((w 0).accept (w 1)).and (((w 2).base (w 3)).and (((w 4).base (w 5)).and
    (((w 0).edge (w 1) (w 2) (w 3)).and
      (((w 0).edge (w 1) (w 4) (w 5)).and ((w 2).lt (w 4))))))

@[expose] public def squareWindow (i j : Fin 6 → α) :
    Test (fun z ↦ squareTest (z ∘ i) (z ∘ j)) := by
  let b := (var (i 0)).pow 2
  let d := (((b.add ((const 25).mul ((var (i 1)).pow 2))).pow 2).mul
    (var (j 0))).mul (const 1681)
  let e := b.mul (var (j 4))
  exact (d.le ((const 128).mul e)).and (e.le ((const 128).mul d))

@[expose] public def blocks {u v : (α → ℕ) → ℕ} (a : Value u) (b : Value v)
    (i j : Fin 6 → α) : Test (fun z ↦ system (u z) (v z) (z ∘ i) (z ∘ j)) :=
  let t := a.add (const 1681)
  (triplet i).and ((triplet j).and (((var (i 0)).le t).and ((t.lt (var (i 4))).and
    ((squareWindow i j).and ((var (j 0)).eq b)))))

@[expose] public def Value.cut {u v : (α → ℕ) → ℕ} (a : Value u) (b : Value v) :
    Test (fun z ↦ v z = cutoff (u z)) := by
  let i (k : Fin 6) : α ⊕ Fin 12 := .inr (Test.first (n:=6) k)
  let j (k : Fin 6) : α ⊕ Fin 12 := .inr (Test.last (m:=6) k)
  have p := blocks (a.lift Sum.inl) (b.lift Sum.inl) i j
  refine (p.hide ?_).congr ?_
  · intro x m n
    change system (u x) (v x) (m ∘ Test.first (n:=6)) (m ∘ Test.last (m:=6)) →
      system (u x) (v x) (n ∘ Test.first (n:=6)) (n ∘ Test.last (m:=6)) → _
    rw [system_iff,system_iff]
    intro l r
    exact Test.joined (l.1.trans r.1.symm) (l.2.1.trans r.2.1.symm)
  · intro x
    change (∃ w : Fin 12 → ℕ, system (u x) (v x) (w ∘ Test.first (n:=6))
      (w ∘ Test.last (m:=6))) ↔ _
    simp_rw [system_iff]
    exact ⟨by rintro ⟨_,_,_,l⟩; exact l,fun l ↦ ⟨Test.join (block (rankAt (u x)))
      (block (rankAt (u x)^2)),by rw [Test.join_first,Test.join_last]; exact ⟨rfl,rfl,l⟩⟩⟩

public lemma count_cut {u v : (α → ℕ) → ℕ} (a : Value u) (b : Value v) :
    (a.cut b).size = 46 := by rfl

end
end MandelbrotArea.Circuit
