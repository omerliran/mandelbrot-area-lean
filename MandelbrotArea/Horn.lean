module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multivariate hypergeometric series of Horn type

A row (a,b,c,d) denotes the factorial (a + b i + c j + d k)!.
Two lists of rows specify the numerator and denominator. Each forward
quotient of coefficients is a ratio of products of affine linear forms.
This is the factorial case of Ore–Sato coefficients.
-/

open Filter Function
open scoped Topology Real

namespace MandelbrotArea.Horn
noncomputable section

public abbrev Index := ℕ × ℕ × ℕ

public structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

@[expose] public def Row.eval (r : Row) (t : Index) : ℕ :=
  r.a + r.b*t.1 + r.c*t.2.1 + r.d*t.2.2

@[expose] public def fac (i : ℕ) : ℂ := i.factorial

@[expose] public def product (rows : List Row) (t : Index) : ℂ :=
  (rows.map fun r ↦ fac (r.eval t)).prod

@[expose] public def coeff (A B : List Row) (t : Index) : ℂ := product A t / product B t

@[expose] public def term (A B : List Row) (x y z : ℂ) (t : Index) : ℂ :=
  coeff A B t * x^t.1 * y^t.2.1 * z^t.2.2

@[expose] public def value (A B : List Row) (x y z : ℂ) : ℂ :=
  ∑' t : Index, term A B x y z t

public lemma fac_ne (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact_mod_cast (Nat.factorial_pos n).ne'

public lemma fac_succ (n : ℕ) : fac (n+1) = (n+1:ℂ)*fac n := by
  simp [fac,Nat.factorial_succ]

public lemma product_ne (s : List Row) (t : Index) : product s t ≠ 0 := by
  induction s with
  | nil => simp [product]
  | cons r s ih =>
    exact mul_ne_zero (fac_ne (r.eval t)) ih

@[expose] public def delta (r : Row) (v : Index) :=
  r.b*v.1 + r.c*v.2.1 + r.d*v.2.2

@[expose] public def shift (s : List Row) (v t : Index) : ℂ :=
  (s.map fun r ↦ ∏ i ∈ Finset.range (delta r v), ((r.eval t:ℂ)+1+i)).prod

public lemma rising (n d : ℕ) :
    fac (n+d) = fac n * ∏ i ∈ Finset.range d, ((n:ℂ)+1+i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,fac_succ,ih,Finset.prod_range_succ]
    push_cast
    ring

public lemma product_shift (s : List Row) (v t : Index) :
    product s (t+v) = product s t * shift s v t := by
  induction s with
  | nil => simp [product,shift]
  | cons r s ih =>
    have a : r.eval (t+v) = r.eval t + delta r v := by
      simp only [Row.eval,delta,Prod.fst_add,Prod.snd_add]
      ring
    change fac (r.eval (t+v)) * product s (t+v) =
      fac (r.eval t) * product s t *
        ((∏ i ∈ Finset.range (delta r v), ((r.eval t:ℂ)+1+i)) * shift s v t)
    rw [a,rising,ih]
    ring

/-- In particular v can be any of the three coordinate unit vectors. -/
public theorem quotient (A B : List Row) (v t : Index) :
    coeff A B (t+v) / coeff A B t = shift A v t / shift B v t := by
  have a := product_ne A t
  have b := product_ne B t
  have c := product_ne B (t+v)
  rw [product_shift] at c
  have u := right_ne_zero_of_mul c
  rw [coeff,coeff,product_shift,product_shift]
  field_simp

end
end MandelbrotArea.Horn
