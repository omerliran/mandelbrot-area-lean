module

public import MandelbrotArea.QuarticCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic expressions for a row of quartic evaluations

Only digits, tests, products, powers and bounded sums are needed for
the tally of rejected points.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

open ArithmeticTerm
variable {L D' B' s' n' : ℕ → ℕ} {a₀ b₀ u₀ v₀ x₀ y₀ : Rows ℕ}

@[expose] public def copy_pack (d : Term D') (a : Term s') (b : Term B')
    (w : Pack L x₀) (i : Pack L y₀) :
    Pack L (fun k j ↦ readCopy (D' k) (s' k) (digit (B' k) (x₀ k j)) (y₀ k j)) :=
  let v := w.digit_of (Pack.scalar i.len (d.add d)) b
  let l := Pack.scalar i.len d
  i.isZero.select (v.mul (Pack.scalar i.len a))
    ((i.le l).select (w.digit_of (l.add (i.sub (Pack.const i.len 1))) b)
      (v.mul (i.sub (Pack.scalar i.len (d.add (.const 1))))))

@[expose] public def test_pack (d : Term D') (a : Term s') (b : Term B')
    (w : Pack L x₀) (i : Pack L y₀) :
    Pack L (fun k j ↦ test (D' k) (s' k) (digit (B' k) (x₀ k j)) (y₀ k j)) :=
  loss_pack (copy_pack d a b w i.left.left) (copy_pack d a b w i.left.right)
    (copy_pack d a b w i.right.left) (fetch_pack d a b w i.right.right)

@[expose] public def main_pack (g : Pack L b₀) (h : Pack L a₀) (v : Pack L v₀)
    (u : Pack L u₀) :
    Pack L (fun k j ↦ main (b₀ k j) (a₀ k j) (v₀ k j) (u₀ k j)) :=
  let z := Pack.const g.len 0
  (((loss_pack v z g g).add (loss_pack u z v v)).add (loss_pack (v.mul h) z u g)).add
    (loss_pack u z g h)

@[expose] public def pair_pack (v : Pack L v₀) (u : Pack L u₀) (x : Pack L x₀)
    (y : Pack L y₀) :
    Pack L (fun k j ↦ pair (v₀ k j) (u₀ k j) (x₀ k j) (y₀ k j)) :=
  let z := Pack.const v.len 0
  (loss_pack y z v x).add (loss_pack (v.mul y) z u x)

@[expose] public def compute_pack (d : Term D') (a : Term s') (b : Term B') (w : Pack L x₀) :
    Pack L (fun k j ↦ compute (D' k) (s' k) (digit (B' k) (x₀ k j))) := by
  have v := w.digit_of (Pack.scalar w.len (d.add d)) b
  have u := w.digit_of (Pack.scalar w.len ((d.add d).add (.const 1))) b
  have A := Pack.scalar w.len d
  have C := Pack.scalar w.len (snd (fst a))
  let Z (k j) := digit (B' k) (x₀ k j)
  let W (k j i) := Z k j (D' k+i)
  let J (k j i) := pair (Z k j (D' k+D' k)) (Z k j (D' k+D' k+1)) (Z k j i) (W k j i)
  let T (k j i) := test (D' k) (s' k) (Z k j) (digit (base (s' k)) (table (s' k)) i)
  refine ((main_pack ((Pack.const w.len 1).add (A.sum Z ?_)) (v.add (A.sum W ?_))
    v u).add (A.sum J ?_)).add (C.sum T ?_)
  · intro E e p
    exact (w.duplicate e p).digit_of (Pack.columns e p w.len) b
  · intro E e p
    exact (w.duplicate e p).digit_of ((A.duplicate e p).add (Pack.columns e p w.len)) b
  · intro E e p
    have i := Pack.columns e p w.len
    exact pair_pack (v.duplicate e p) (u.duplicate e p) ((w.duplicate e p).digit_of i b)
      ((w.duplicate e p).digit_of ((A.duplicate e p).add i) b)
  · intro E e p
    have i := Pack.columns e p w.len
    have m := Pack.scalar i.len (snd (snd a))
    exact test_pack d a b (w.duplicate e p) (m.digit_of i (fst (snd a)))

end
end MandelbrotArea.LatticeTheta.Quartic
