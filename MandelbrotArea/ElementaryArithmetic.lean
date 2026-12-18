module

public import MandelbrotArea.Plateau
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous realizations of arithmetic on natural numbers

For b ≥ 1 the number (a+1/2)/b is at least 1/(2b) from either
end of the unit interval containing it. This lets the plateau formula
perform division exactly at every natural input.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

/-- Continuous integer division, including the natural convention a/0 = 0. -/
@[expose] public def quotient (x y : ℝ) :=
  min 1 y * plateau (2*y) ((x+1/2) / max 1 y)

/-- Continuous exponentiation agreeing with 0^0 = 1 on the lattice. -/
@[expose] public def power (x y : ℝ) :=
  max (min 1 x) (1-min 1 y) * Real.exp (y*Real.log (max 1 x))

public theorem Elementary.quot {f g} (p : Elementary f) (q : Elementary g) :
    Elementary (fun t ↦ quotient (f t) (g t)) :=
  (one.inf q).mul ((two.mul q).level ((p.add half).div (one.sup q)
    (fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _))))

public theorem Elementary.pow {f g} (p : Elementary f) (q : Elementary g) :
    Elementary (fun t ↦ power (f t) (g t)) :=
  ((one.inf p).sup (one.sub (one.inf q))).mul
    (q.mul ((one.sup p).log (fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).exp

public lemma quotient_nat (a b : ℕ) : quotient a b = (↑(a/b) : ℝ) := by
  by_cases z : b = 0
  · simp [quotient,z]
  have bp : 0 < b := Nat.pos_of_ne_zero z
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast bp
  have b0 : (0:ℝ) < b := zero_lt_one.trans_le b1
  let u : ℝ := (a+1/2) / (b:ℝ) - ↑(a/b)
  have e : 2*b*u = 2*(a:ℝ) + 1 - 2*b*↑(a/b) := by
    unfold u
    field_simp
  have p : (b:ℝ)*↑(a/b) ≤ a := by exact_mod_cast Nat.mul_div_le a b
  have q : (a:ℝ)+1 ≤ (b:ℝ)*(↑(a/b)+1) := by
    exact_mod_cast (show a+1 ≤ b*(a/b+1) from Nat.lt_mul_div_succ a bp)
  rw [quotient,min_eq_left b1,max_eq_right b1,one_mul,
    show ((a:ℝ)+1/2)/b = ↑(a/b)+u by unfold u; ring]
  exact plateau_eq (by positivity) (by linarith) (by rw [mul_sub,mul_one]; linarith) _

public lemma power_nat (a b : ℕ) : power a b = (↑(a^b) : ℝ) := by
  rw [power,Nat.cast_pow,Real.exp_nat_mul,Real.exp_log (lt_of_lt_of_le zero_lt_one
    (le_max_left _ _))]
  rcases Nat.eq_zero_or_pos a with e|h
  · rcases Nat.eq_zero_or_pos b with v|k
    · norm_num [e,v]
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast k
    simp [e,min_eq_left b1,k.ne']
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast h
  rw [min_eq_left a1,max_eq_right a1,max_eq_left (sub_le_self _ (by positivity)),one_mul]

/-- The expression f agrees with some elementary function at every natural input. -/
@[expose] public def Realized (f : ℕ → ℕ) :=
  ∃ F : ℝ → ℝ, Elementary F ∧ ∀ n : ℕ, F n = (f n : ℝ)

public theorem Formula.realize {f : ℕ → ℕ} (h : Formula f) : Realized f := by
  induction h with
  | input => exact ⟨_,.input,fun _ ↦ rfl⟩
  | const a => exact ⟨_,.nat a,fun _ ↦ rfl⟩
  | add _ _ i j =>
    obtain ⟨_,u,x⟩ := i
    obtain ⟨_,v,y⟩ := j
    exact ⟨_,u.add v,fun n ↦ by rw [x,y,Nat.cast_add]⟩
  | @sub f g _ _ i j =>
    obtain ⟨_,u,x⟩ := i
    obtain ⟨_,v,y⟩ := j
    refine ⟨_,(u.sub v).sup .zero,fun n ↦ ?_⟩
    dsimp only
    rw [x,y]
    rcases le_total (g n) (f n) with p|p
    · rw [Nat.cast_sub p,max_eq_left (sub_nonneg.mpr (by exact_mod_cast p))]
    · rw [Nat.sub_eq_zero_of_le p,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast p))]
  | mul _ _ i j =>
    obtain ⟨_,u,x⟩ := i
    obtain ⟨_,v,y⟩ := j
    exact ⟨_,u.mul v,fun n ↦ by rw [x,y,Nat.cast_mul]⟩
  | div _ _ i j =>
    obtain ⟨_,u,x⟩ := i
    obtain ⟨_,v,y⟩ := j
    exact ⟨_,u.quot v,fun n ↦ by rw [x,y,quotient_nat]⟩
  | pow _ _ i j =>
    obtain ⟨_,u,x⟩ := i
    obtain ⟨_,v,y⟩ := j
    exact ⟨_,u.pow v,fun n ↦ by rw [x,y,power_nat]⟩

end
end MandelbrotArea.ArithmeticTerm
