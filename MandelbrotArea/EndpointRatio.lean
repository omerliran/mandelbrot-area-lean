module

public import MandelbrotArea.ShortestInterval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivative versus secant by cross ratios at an endpoint

The two ends of the larger interval give opposite comparisons. They
are propagated by a single polynomial identity on each monotone branch.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

@[expose] public def Controls (d x y z : ℝ) :=
  (0 ≤ (x-y)*(y-z) → d*|y-z| ≤ |x-y| * |x-z|) ∧
  (0 ≤ (y-x)*(x-z) → |x-y| * |x-z| ≤ d*|y-z|)

namespace Controls
variable {x y z d : ℝ}

public lemma base (x y z : ℝ) : Controls |x-y| x y z := by
  constructor
  · intro h
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply sq_le_sq.mp
    nlinarith [sq_nonneg (x-y)]
  · intro h
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply sq_le_sq.mp
    nlinarith [sq_nonneg (y-x)]

public lemma step (c : ℝ) (h : Controls d x y z) (a : 0 < (x+y)*(x+z))
    (b : 0 < (x+y)*(y+z)) (p : 0 ≤ 2*x*(y+z)) :
    Controls (|2*x| * d) (realMap c x) (realMap c y) (realMap c z) := by
  have v (u w : ℝ) : realMap c u-realMap c w = (u-w)*(u+w) := by
    unfold realMap; ring
  have u : |2*x| * d*|realMap c y-realMap c z| = d*|y-z| * (2*x*(y+z)) := by
    rw [v,abs_mul (y-z),← abs_of_nonneg p,abs_mul (2*x)]
    ring
  have w : |realMap c x-realMap c y| * |realMap c x-realMap c z| =
      |x-y| * |x-z| * ((x+y)*(x+z)) := by
    rw [v,v,abs_mul,abs_mul,← abs_of_pos a,abs_mul]
    ring
  unfold Controls
  rw [u,w]
  constructor
  · intro t
    have k : 0 ≤ (x-y)*(y-z) := by
      rw [v,v] at t
      apply (mul_nonneg_iff_of_pos_right b).mp
      linarith
    have j := mul_le_mul_of_nonneg_right (h.1 k) p
    refine j.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (x-y)]
  · intro t
    have k : 0 ≤ (y-x)*(x-z) := by
      rw [v,v] at t
      apply (mul_nonneg_iff_of_pos_right a).mp
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_right (h.2 k) p)
    linarith

public lemma branch (c : ℝ) (h : Controls d x y z)
    (t : (0 < x ∧ 0 < y ∧ 0 ≤ z) ∨ (x < 0 ∧ y < 0 ∧ z ≤ 0)) :
    Controls (|2*x| * d) (realMap c x) (realMap c y) (realMap c z) := by
  rcases t with ⟨i,j,k⟩|⟨i,j,k⟩
  · exact h.step c (by positivity) (by positivity) (by positivity)
  · exact h.step c (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

end Controls

@[expose] public def weight (c : ℝ) (q i : ℕ) :=
  ‖dyn (c:ℂ) (i-1)‖*|Q c q|^2

variable {c A B : ℝ} {q i : ℕ}

public lemma weight_first (c : ℝ) (q : ℕ) :
    weight c q 1 = |Q c 1-Q c (1+q)| := by
  rw [← width_eq,start_width]
  simp [weight,dyn,orbit]

public lemma weight_step (c : ℝ) (q : ℕ) (p : 0 < i) :
    weight c q (i+1) = |2*Q c i| * weight c q i := by
  have e : critical (i-1) (c:ℂ) = Q c i := by
    rw [← zero_start,coe_Q,Nat.sub_add_cancel p]
  rw [weight,weight,Nat.add_sub_cancel,← Nat.sub_add_cancel p,dyn_succ,Nat.sub_add_cancel p,
    e,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc (2*|Q c i|)]

namespace Track
variable (r : Track c q)
include r

public lemma control (p : 0 < i) (u : i ≤ q) (h : Collar c q i A B) {z : ℝ}
    (v : z = A ∨ z = B) : Controls (weight c q i) (Q c i) (Q c (i+q)) z := by
  induction i,p using Nat.le_induction generalizing A B z with
  | base => rw [weight_first]; exact Controls.base _ _ _
  | succ i p ih =>
    obtain ⟨L,R,k,t⟩ := h.pull r p u
    obtain ⟨y,hy,rfl⟩ : ∃ y, (y = L ∨ y = R) ∧ z = realMap c y := by
      rcases v with rfl|rfl <;> rcases t with ⟨_,a,b⟩|⟨_,a,b⟩
      · exact ⟨L,Or.inl rfl,a⟩
      · exact ⟨R,Or.inr rfl,a⟩
      · exact ⟨R,Or.inr rfl,b⟩
      · exact ⟨L,Or.inl rfl,b⟩
    have a := k.contains (in_first c q i)
    have b := k.contains (in_last c q i)
    rw [mem_Ioo] at a b
    rw [weight_step c q p,Nat.succ_add,Q_next,Q_next]
    apply (ih (Nat.le_of_succ_le u) k hy).branch c
    rcases t with ⟨n,_,_⟩|⟨n,_,_⟩
    · exact Or.inl ⟨by linarith,by linarith,by rcases hy with rfl|rfl <;> linarith⟩
    · exact Or.inr ⟨by linarith,by linarith,by rcases hy with rfl|rfl <;> linarith⟩

end Track

end RealBounds

end
end MandelbrotArea.Periods.Renorm
