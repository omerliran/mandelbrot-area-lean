module

public import MandelbrotArea.FactorSyntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic residuals with a unique extension of every valid input
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open LatticeTheta
open LatticeTheta.Quartic (left right V U readV B YB cost main pair residual)
open Atom (read)
open Circuit.Test (first last)

namespace Tests
variable {α : Type} {f : (α → ℕ) → ℕ}

@[expose] public def diff (p : Tests f) (x : α → ℕ) (i : Fin p.rows.length) :=
  (p.rows.get i).diff x

public theorem sum_sq (p : Tests f) (x : α → ℕ) :
    (∑ i, (p.diff x i).natAbs^2) = f x := by
  rw [← p.total,price]
  conv_rhs => rw [← List.ofFn_get p.rows,List.map_ofFn,List.sum_ofFn]
  rfl

public theorem zero (p : Tests f) (x : α → ℕ) : (∀ i, p.diff x i = 0) ↔ f x = 0 := by
  rw [← p.sum_sq,Finset.sum_eq_zero_iff]
  simp

public theorem budget (p : Tests f) (x : α → ℕ) :
    f x ≤ p.rows.length * size (p.diff x)^2 := by
  rw [← p.sum_sq]
  have h (i : Fin p.rows.length) (_ : i ∈ Finset.univ) :
      (p.diff x i).natAbs^2 ≤ size (p.diff x)^2 :=
    Nat.pow_le_pow_left ((Nat.le_succ _).trans (rank _ _)) _
  simpa using Finset.sum_le_sum h
end Tests

namespace Register

variable {d : ℕ}

@[expose] public def low (i : Fin d) :
    Linear (fun z : Fin (Quartic.size d) → ℕ ↦ left z i) :=
  .var (first (n:=d+2) i)

@[expose] public def high (i : Fin d) :
    Linear (fun z : Fin (Quartic.size d) → ℕ ↦ right z i) :=
  .var (last (m:=d) (first (n:=2) i))

@[expose] public def a (d : ℕ) : Linear (V (D:=d)) :=
  .var (last (m:=d) (last (m:=d) (0:Fin 2)))

@[expose] public def b (d : ℕ) : Linear (U (D:=d)) :=
  .var (last (m:=d) (last (m:=d) (1:Fin 2)))

@[expose] public def raw (s : ℕ) (t : Atom (Option (Fin d))) :
    Linear (fun z : Fin (Quartic.size d) → ℕ ↦ read (put s (left z)) t) :=
  match t with
  | .inl none => .lit s
  | .inl (some i) => low i
  | .inr k => .lit k

@[expose] public def copy (s : ℕ) (t : Atom (Option (Fin d))) :
    Linear (fun z : Fin (Quartic.size d) → ℕ ↦ readV (V z) s (right z) t) :=
  match t with
  | .inl none => (a d).times s
  | .inl (some i) => high i
  | .inr k => (a d).times k

@[expose] public def gate (s : ℕ) (g : Gate (Option (Fin d))) :
    Tests (fun z : Fin (Quartic.size d) → ℕ ↦ cost (V z) s (left z) (right z) g) :=
  Tests.test (.linear (copy s g.a)) (.linear (copy s g.b)) (copy s g.c) (raw s g.d)

@[expose] public def anchor (d : ℕ) :
    Tests (fun z : Fin (Quartic.size d) → ℕ ↦ main (B (left z)) (YB (V z) (right z)) (V z) (U z)) :=
  let b₁ := (Linear.lit 1).plus (Linear.sum Finset.univ (low (d:=d)))
  let b₂ := (a d).plus (Linear.sum Finset.univ (high (d:=d)))
  let v := a d
  let u := b d
  let P := Tests.check (.linear v) b₁ b₁
  let Q := Tests.check (.linear u) v v
  let R := Tests.check (.prod v b₂) u b₁
  let S := Tests.check (.linear u) b₁ b₂
  ((P.plus Q).plus R).plus S

@[expose] public def item (i : Fin d) :
    Tests (fun z : Fin (Quartic.size d) → ℕ ↦ pair (V z) (U z) (left z i) (right z i)) :=
  (Tests.check (.linear (high i)) (a d) (low i)).plus
    (Tests.check (.prod (a d) (high i)) (b d) (low i))

@[expose] public def system (s : ℕ) (l : List (Gate (Option (Fin d)))) :
    Tests (residual s l) :=
  ((anchor d).plus (Tests.sum Finset.univ (item (d:=d)))).plus
    (Tests.list l (gate (d:=d) s))

end Register

end
end MandelbrotArea.Factors
