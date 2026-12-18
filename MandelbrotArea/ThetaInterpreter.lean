module

public import MandelbrotArea.ThetaEnumeration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Compiling the evaluator into elementary arithmetic

One formula suffices for every number of registers, number of
equations, input value and level. It does not depend on any
particular template.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm

variable {L D B s n : ℕ → ℕ} {u v x y : Rows ℕ}

@[expose] public def fst (a : Term s) : Term (fun k ↦ (s k).unpair.1) :=
  (Pack.scalar (Term.const 1) a).left.single

@[expose] public def snd (a : Term s) : Term (fun k ↦ (s k).unpair.2) :=
  (Pack.scalar (Term.const 1) a).right.single

@[expose] public def fetch_pack (d : Term D) (a : Term s) (b : Term B)
    (w : Pack L x) (i : Pack L y) :
    Pack L (fun k j ↦ fetch (D k) (s k) (digit (B k) (x k j)) (y k j)) :=
  i.isZero.select (Pack.scalar i.len a)
    ((i.le (Pack.scalar i.len d)).select (w.digit_of (i.sub (Pack.const i.len 1)) b)
      (i.sub (Pack.scalar i.len (d.add (.const 1)))))

@[expose] public def loss_pack (a : Pack L u) (b : Pack L v) (c : Pack L x) (d : Pack L y) :
    Pack L (fun k j ↦ loss (u k j) (v k j) (x k j) (y k j)) :=
  (((a.add b).sub (c.mul d)).square).add (((c.mul d).sub (a.add b)).square)

@[expose] public def instruction_pack (d : Term D) (a : Term s) (b : Term B)
    (w : Pack L x) (i : Pack L y) :
    Pack L (fun k j ↦ instruction (D k) (s k) (digit (B k) (x k j)) (y k j)) :=
  loss_pack (fetch_pack d a b w i.left.left) (fetch_pack d a b w i.left.right)
    (fetch_pack d a b w i.right.left) (fetch_pack d a b w i.right.right)

@[expose] public def run_pack (a : Term s) (b : Term B) (w : Pack L x) :
    Pack L (fun k j ↦ run (s k) (digit (B k) (x k j))) := by
  unfold run
  apply (Pack.scalar w.len (snd (fst a))).sum
  intro E e p
  have i := Pack.columns e p w.len
  have table := Pack.scalar i.len (snd (snd a))
  exact instruction_pack (fst (fst a)) a b (w.duplicate e p)
    (table.digit_of i (fst (snd a)))

@[expose] public def offset_pack (d : Term D) (b : Term B) (w : Pack L x) :
    Pack L (fun k j ↦ offset (D k) (digit (B k) (x k j))) := by
  have A := Pack.scalar w.len d
  refine (Pack.const w.len 3).add (A.mul (A.sum (fun k j i ↦ digit (B k) (x k j) i) ?_))
  intro E e p
  exact (w.duplicate e p).digit_of (Pack.columns e p w.len) b

@[expose] public def bad_pack (a : Term s) (h : Term n) (b : Term B) (w : Pack L x) :
    Pack L (fun k j ↦ truth (bad (s k) (n k) (digit (B k) (x k j)))) := by
  have r := run_pack a b w
  have l := offset_pack (fst (fst a)) b w
  have i := w.digit_of (Pack.const w.len 0) b
  exact (r.isZero.neg.and ((i.add (l.mul r)).eq (Pack.scalar w.len h))).pack

@[expose] public def misses_term (a : Term s) (h : Term n) :
    Term (fun k ↦ misses (s k) (n k)) := by
  have d := fst (fst a)
  have b := ((h.sub (.const 3)).div d).add (.const 1)
  have i := Pack.scalar (Term.const 1) (b.pow d)
  refine (i.sum (fun k _ j ↦ truth (bad (s k) (n k)
    (digit (side (dim (s k)) (n k)) j))) ?_).single
  intro E e p
  exact bad_pack a h b (Pack.columns e p i.len)

@[expose] public def quota (f : ℕ → ℕ) (s n : ℕ) := f n - misses s n

@[expose] public def correction {f : ℕ → ℕ} (p : Term f) : Term (request (quota f)) :=
  let a := fst Term.input
  let h := ((snd Term.input).sub a).sub (.const 1)
  (p.comp h).sub (misses_term a h)

@[expose] public def diagonal {f : ℕ → ℕ} (p : Term f) : Template :=
  template (correction p)

public theorem diagonal_spec {f : ℕ → ℕ} (p : Term f) : (diagonal p).Spec (quota f) :=
  template_spec (correction p)

end
end MandelbrotArea.LatticeTheta
