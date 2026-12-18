module

public import MandelbrotArea.ThetaTemplate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A quintic polynomial on the whole lattice

Its value is the requested level plus one on valid assignments.
On other assignments the linear factor supplies a bound on every
coordinate. This keeps their number under control at every height.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open MvPolynomial PolynomialGrid
open Circuit.Test (first)
open Atom (read)

variable {α : Type} {D : ℕ}

@[expose] public def loss (a b c d : ℕ) := (a+b-c*d)^2 + (c*d-(a+b))^2

public lemma loss_zero (a b c d : ℕ) : loss a b c d = 0 ↔ a+b = c*d := by
  simp only [loss,Nat.add_eq_zero_iff,pow_eq_zero_iff (by decide : 2 ≠ 0),Nat.sub_eq_zero_iff_le]
  omega

public lemma loss_int (a b c d : ℕ) : (loss a b c d:ℤ) = ((a:ℤ)+b-c*d)^2 := by
  rcases le_total (c*d) (a+b) with e|e
  · rw [loss,Nat.sub_eq_zero_of_le e,zero_pow (by decide : 2 ≠ 0),add_zero,
      Nat.cast_pow,Nat.cast_sub e,Nat.cast_add,Nat.cast_mul]
  · rw [loss,Nat.sub_eq_zero_of_le e,zero_pow (by decide : 2 ≠ 0),zero_add,
      Nat.cast_pow,Nat.cast_sub e,Nat.cast_add,Nat.cast_mul]
    ring

@[expose] public def penalty (x : α → ℕ) (g : Gate α) :=
  loss (read x g.a) (read x g.b) (read x g.c) (read x g.d)

@[expose] public def energy (x : α → ℕ) (l : List (Gate α)) :=
  (l.map (penalty x)).sum

public lemma energy_zero (x : α → ℕ) (l : List (Gate α)) : energy x l = 0 ↔ valid x l := by
  induction l with
  | nil => simp [energy,valid]
  | cons a l ih =>
    change penalty x a + energy x l = 0 ↔ _
    rw [valid_cons,Nat.add_eq_zero_iff,ih,penalty,loss_zero]
    rfl

@[expose] public def linear (s : ℕ) : Atom (Option α) → MvPolynomial α ℤ
  | .inl none => C (s:ℤ)
  | .inl (some i) => X i
  | .inr k => C (k:ℤ)

public lemma linear_eval (s : ℕ) (x : α → ℕ) (a : Atom (Option α)) :
    evalZ (linear s a) x = (read (put s x) a:ℤ) := by
  rcases a with (_|i)|k <;> simp [evalZ,linear,Atom.read,put]

@[expose] public def square (s : ℕ) (g : Gate (Option α)) : MvPolynomial α ℤ :=
  (linear s g.a + linear s g.b - linear s g.c * linear s g.d)^2

public lemma square_eval (s : ℕ) (x : α → ℕ) (g : Gate (Option α)) :
    evalZ (square s g) x = (penalty (put s x) g:ℤ) := by
  simp only [penalty,loss_int,← linear_eval]
  simp only [evalZ,square,map_pow,map_add,map_sub,map_mul]

@[expose] public def squares (s : ℕ) (l : List (Gate (Option α))) := (l.map (square s)).sum

public lemma squares_eval (s : ℕ) (x : α → ℕ) (l : List (Gate (Option α))) :
    evalZ (squares s l) x = (energy (put s x) l:ℤ) := by
  induction l with
  | nil => simp [energy,squares,evalZ]
  | cons a l ih =>
    change evalZ (square s a + squares s l) x = ((penalty (put s x) a + energy (put s x) l:ℕ):ℤ)
    rw [Nat.cast_add,← ih,← square_eval]
    exact map_add _ _ _

@[expose] public def scale (x : Fin D → ℕ) := 3 + D * ∑ i, x i

@[expose] public def Template.level (t : Template) (s : ℕ) (x : Fin (2+t.m) → ℕ) :=
  x (first (0:Fin 2)) + scale x * energy (put s x) t.tests

@[expose] public def Template.poly (t : Template) (s : ℕ) : MvPolynomial (Fin (2+t.m)) ℤ :=
  X (first (0:Fin 2)) +
    (3 + C ((2+t.m:ℕ):ℤ) * ∑ i, X i) * squares s t.tests + 1

public theorem Template.eval (t : Template) (s : ℕ) (x : Fin (2+t.m) → ℕ) :
    evalZ (t.poly s) x = ((t.level s x + 1:ℕ):ℤ) := by
  unfold Template.level scale
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,← squares_eval]
  simp [Template.poly,evalZ]

public lemma Template.pass (t : Template) (s : ℕ) (x : Fin (2+t.m) → ℕ)
    (v : t.Accept s x) : t.level s x = x (first (0:Fin 2)) := by
  rw [Template.level,(energy_zero _ _).mpr v,mul_zero,add_zero]

public lemma Template.fail (t : Template) (s : ℕ) (x : Fin (2+t.m) → ℕ)
    (v : ¬ t.Accept s x) : scale x ≤ t.level s x :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mt (energy_zero _ _).mp v)))
    (Nat.le_add_left _ _)

end
end MandelbrotArea.LatticeTheta
