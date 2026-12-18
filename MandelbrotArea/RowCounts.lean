module

public import MandelbrotArea.OrbitRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite arithmetic terms for the two original grid counts

The two final expressions take the mesh index n as their only input.
Neither expression has a loop, a bounded quantifier, or a sum in its
grammar. Their sizes are independent of n.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open Periods

variable {L : ℕ → ℕ} {m q j u v s : Rows ℕ} {a : Rows Grid.Point} {d : Rows ℚ}

@[expose] public noncomputable def cell (A : Points L a) (D : Numeric L d)
    (Q : Pack L q) (M : Pack L m) (J : Pack L j) :
    Test L (fun n i ↦ Grid.checkCell (a n i) (d n i) (q n i) (m n i) (j n i) = true) := by
  have P := A.initial M
  have R := Numeric.half J
  obtain ⟨t,w,e⟩ := A.run P R D Q
  have f := (A.run P (Numeric.const Q.len 0) D Q).2.2
  have g := (w.norm.lt (Numeric.const Q.len (1/16))).and
    ((((t.difference P).norm).lt (R.square.div 16)).and
      ((e.lt (Numeric.const Q.len (1/4))).and (f.lt (R.div 4))))
  apply g.congr
  intro n i _
  simp [Grid.checkCell]

@[expose] public noncomputable def grid_base (H : Pack L s) (X : Pack L u) (Y : Pack L v) :
    Points L (fun n i ↦ Grid.base (s n i) (u n i,v n i)) :=
  ⟨(Numeric.const H.len (-3)).add ((Numeric.nat X).mul (Numeric.half H)),
    (Numeric.const H.len (-3)).add ((Numeric.nat Y).mul (Numeric.half H))⟩

@[expose] public noncomputable def accept_grid (H : Pack L s) (X : Pack L u) (Y : Pack L v) :
    Test L (fun n i ↦ Grid.accepts (s n i) (u n i,v n i) = true) := by
  let t := fun n i b c r ↦ Grid.checkCell (Grid.base (s n i) (u n i,v n i))
    (2*Grid.halfPower (s n i)) b c r = true
  let w := fun n i ↦ ∃ b < s n i+1, ∃ c < s n i+1, ∃ r < s n i+1, t n i b c r
  have p : Test L w := by
    have k := H.add (Pack.const H.len 1)
    apply Test.any k
    intro D d g
    have S := H.duplicate d g
    have B := Pack.columns d g H.len
    apply Test.any (k.duplicate d g)
    intro E e h
    have C := Pack.columns e h S.len
    apply Test.any ((k.duplicate d g).duplicate e h)
    intro F f l
    have Z := ((S.duplicate e h).duplicate f l)
    exact cell (grid_base Z (((X.duplicate d g).duplicate e h).duplicate f l)
      (((Y.duplicate d g).duplicate e h).duplicate f l))
      ((Numeric.const Z.len 2).mul (Numeric.half Z)) ((B.duplicate e h).duplicate f l)
      (C.duplicate f l) (Pack.columns f l C.len)
  apply p.congr
  intro n i _
  simp [Grid.accepts,w,t,List.any_eq_true]

@[expose] public noncomputable def escape_grid (H : Pack L s) (X : Pack L u) (Y : Pack L v) :
    Test L (fun n i ↦ Grid.exits (s n i) (u n i,v n i) = true) := by
  let t := fun n i j ↦
    let x := Grid.base (s n i) (u n i,v n i)
    let r := 2 * Grid.halfPower (s n i)
    (2+Grid.bound x x r r j)^2 < Grid.sq (Grid.initial x j)
  have p : Test L (fun n i ↦ ∃ j < s n i+1, t n i j) := by
    apply Test.any (H.add (Pack.const H.len 1))
    intro D d g
    have S := H.duplicate d g
    have A := grid_base S (X.duplicate d g) (Y.duplicate d g)
    have B := Pack.columns d g H.len
    have R := (Numeric.const S.len 2).mul (Numeric.half S)
    have f := (A.run A R R B).2.2
    exact ((Numeric.const S.len 2).add f).square.lt (A.initial B).norm
  apply p.congr
  intro n i _
  simp [Grid.exits,t,List.any_eq_true]

@[expose] public noncomputable def grid_count {f : ℕ → ℕ × ℕ → Bool}
    (r : ∀ {L : ℕ → ℕ} {s u v : Rows ℕ}, Pack L s → Pack L u → Pack L v →
      Test L (fun n i ↦ f (s n i) (u n i,v n i) = true)) (H : Pack L s) :
    Pack L (fun n i ↦ ((Periods.indices (s n i)).filter (fun k ↦ f (s n i) k = true)).card) := by
  have d := (Pack.const H.len 6).mul (H.pow 2)
  let g := fun n i x y ↦ truth (f (s n i) (x,y) = true)
  have w : Pack L (fun n i ↦ ∑ x ∈ range (6*2^s n i), ∑ y ∈ range (6*2^s n i), g n i x y) := by
    apply d.sum
    intro D a p
    apply (d.duplicate a p).sum
    intro E b t
    have S := H.duplicate a p
    exact (r (S.duplicate b t) ((Pack.columns a p H.len).duplicate b t) (Pack.columns b t S.len)).pack
  apply w.congr
  intro n i _
  rw [Periods.indices,Finset.card_filter,Finset.sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases a : f (s n i) (x,y) = true <;> simp [g,a]

@[expose] public noncomputable def selected_rows (H : Pack L s) :
    Pack L (fun n i ↦ (Grid.selected (s n i)).card) :=
  grid_count (f := Grid.accepts) accept_grid H

@[expose] public noncomputable def escaped_rows (H : Pack L s) :
    Pack L (fun n i ↦ (Grid.escaped (s n i)).card) :=
  grid_count (f := Grid.exits) escape_grid H

@[expose] public noncomputable def selected_term : Term (fun n ↦ (Grid.selected n).card) :=
  (selected_rows (Pack.scalar (Term.const 1) Term.input)).single

@[expose] public noncomputable def escaped_term : Term (fun n ↦ (Grid.escaped n).card) :=
  (escaped_rows (Pack.scalar (Term.const 1) Term.input)).single

end MandelbrotArea.ArithmeticTerm
