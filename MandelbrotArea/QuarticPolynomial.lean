module

public import MandelbrotArea.QuarticForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single positive integer polynomial of degree at most four

In 2D+2 variables the exponent has the form 1+n plus a constant
times a sum of squares of polynomials of degree at most two.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

open MvPolynomial PolynomialGrid
variable {α : Type} {f : ℕ → ℕ}

@[expose] public def one (i : Fin D) :
    Form 1 (fun z : Fin (size D) → ℕ ↦ left z i) :=
  Form.var (first (n:=D+2) i)

@[expose] public def two (i : Fin D) :
    Form 1 (fun z : Fin (size D) → ℕ ↦ right z i) :=
  Form.var (last (m:=D) (first (n:=2) i))

@[expose] public def vs (D : ℕ) : Form 1 (V (D:=D)) :=
  Form.var (last (m:=D) (last (m:=D) (0:Fin 2)))

@[expose] public def us (D : ℕ) : Form 1 (U (D:=D)) :=
  Form.var (last (m:=D) (last (m:=D) (1:Fin 2)))

@[expose] public def raw (s : ℕ) (a : Atom (Option (Fin D))) :
    Form 1 (fun z : Fin (size D) → ℕ ↦ read (put s (left z)) a) :=
  match a with
  | .inl none => Form.lit s 1
  | .inl (some i) => one i
  | .inr k => Form.lit k 1

@[expose] public def copy (s : ℕ) (a : Atom (Option (Fin D))) :
    Form 1 (fun z : Fin (size D) → ℕ ↦ readV (V z) s (right z) a) :=
  match a with
  | .inl none => (vs D).times (Form.lit s 0)
  | .inl (some i) => two i
  | .inr k => (vs D).times (Form.lit k 0)

@[expose] public def gate (s : ℕ) (g : Gate (Option (Fin D))) :
    Form 4 (fun z : Fin (size D) → ℕ ↦ cost (V z) s (left z) (right z) g) :=
  Form.test ((copy s g.a).raise (by decide)) ((copy s g.b).raise (by decide))
    (copy s g.c) (raw s g.d)

@[expose] public def head (D : ℕ) :
    Form 4 (fun z : Fin (size D) → ℕ ↦ main (B (left z)) (YB (V z) (right z)) (V z) (U z)) :=
  let b := (Form.lit 1 1).plus (Form.sum Finset.univ (one (D:=D)))
  let a := (vs D).plus (Form.sum Finset.univ (two (D:=D)))
  let v := vs D
  let u := us D
  let P := (v.raise (n:=2) (by decide)).check b b
  let Q := (u.raise (n:=2) (by decide)).check v v
  let R := (v.times a).check u b
  let S := (u.raise (n:=2) (by decide)).check b a
  ((P.plus Q).plus R).plus S

@[expose] public def item (i : Fin D) :
    Form 4 (fun z : Fin (size D) → ℕ ↦ pair (V z) (U z) (left z i) (right z i)) :=
  (((two i).raise (n:=2) (by decide)).check (vs D) (one i)).plus
    (((vs D).times (two i)).check (us D) (one i))

@[expose] public def system (s : ℕ) (l : List (Gate (Option (Fin D)))) :
    Form 4 (residual s l) :=
  ((head D).plus (Form.sum Finset.univ (item (D:=D)))).plus
    (Form.list l (gate (D:=D) s))

@[expose] public def exponent (t : Template) : Form 4 (fun z ↦ level t z + 1) :=
  let u := (one (first (n:=t.m) (0:Fin 2))).raise (n:=4) (by decide)
  let v := (Form.lit (weight (2+t.m)) 0).times (system t.seed t.tests)
  (u.plus v).plus (Form.lit 1 4)

@[expose] public def polynomial (p : Term f) := (exponent (diagonal p)).p

public theorem degree (p : Term f) : (polynomial p).totalDegree ≤ 4 :=
  (exponent _).degree

public theorem positive (p : Term f) (x) : 0 < evalZ (polynomial p) x := by
  rw [polynomial,Form.value]
  positivity

public theorem series (p : Term f) (h : Room f) (q : ℂ) {z : ℂ} :
    HasSum (term (polynomial p) q) z ↔
      HasSum (fun n ↦ (f n:ℂ) * q^(n+1)) z := by
  have e : term (polynomial p) q = fun x ↦ q ^ (level (diagonal p) x + 1) := by
    funext x
    rw [term,polynomial,Form.value,Int.toNat_natCast]
  rw [e]
  exact group _ (exact_levels p h) (fun n ↦ q^(n+1))

end
end MandelbrotArea.LatticeTheta.Quartic
