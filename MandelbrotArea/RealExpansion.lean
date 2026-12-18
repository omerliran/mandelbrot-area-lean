module

public import MandelbrotArea.RealAway
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Multibrot.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A weighted expansion estimate for arbitrary critical segments

Each block expands by a fixed factor after a penalty proportional
to the distance between its endpoints. Small displacements use the
repelling theorem. Large displacements use only separation from the
critical point and the chain rule.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

variable {δ B T : ℝ}

@[expose] public def Away (x : ℝ) (n : ℕ) (δ : ℝ) :=
  ∀ i, 0 < i → i < n → δ ≤ |Q x i|

public lemma separated (r : Row x q) (s : FullRun x q m) :
    Away x (q*(m+2)) (clearance q) := fun _ p l ↦ (clearance_run r s p l).le

public lemma scale_product (h : Away x n δ) (b : 0 < δ) (a : 0 < i) (l : q+i ≤ n) :
    (2*δ)^q ≤ ‖mulAt x (Q x i) q‖ := by
  induction q with
  | zero => simp [mulAt,orbit]
  | succ q ih =>
    rw [mulAt_step,norm_mul,norm_mul,point,coe_Q,← iterate_add_apply,← coe_Q,← coe_Q,
      Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num,pow_succ']
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h _ (by omega) (by omega)) (by norm_num))
      (ih (by omega)) (by positivity) (by positivity)

public structure Expansion (q : ℕ) (δ B T : ℝ) : Prop where
  factor : 1 < B
  cost : 0 < T
  growth : ∀ x n i, Row x q → Away x n δ → 0 < i → q+i ≤ n →
    B ≤ Real.exp (T*|Q x (q+i)-Q x i|) * ‖mulAt x (Q x i) q‖

public theorem expansion (p : 0 < q) (b : 0 < δ) :
    ∃ B T, Expansion q δ B T := by
  obtain ⟨a,t,f⟩ := uniform_cost p
  let B := 1+a/2
  let L := (2*δ)^q
  let T := (B/L)/(a/2)
  have v : 0 < B := by unfold B; positivity
  have u : 0 < L := by unfold L; positivity
  have w : 0 < T := by unfold T; positivity
  refine ⟨B,T,by unfold B; linarith,w,fun x n i r h e l ↦ ?_⟩
  have g := f x r i
  by_cases d : a/2 ≤ |Q x (q+i)-Q x i|
  · have k : B/L ≤ Real.exp (T*|Q x (q+i)-Q x i|) := by
      have o := mul_le_mul_of_nonneg_left d w.le
      rw [show T*(a/2) = B/L from div_mul_cancel₀ _ (by positivity)] at o
      linarith [Real.add_one_le_exp (T*|Q x (q+i)-Q x i|)]
    exact (div_le_iff₀ u |>.mp k).trans (mul_le_mul_of_nonneg_left
      (scale_product h b e l) (Real.exp_pos _).le)
  · have m : B ≤ ‖mulAt x (Q x i) q‖ := by
      unfold B
      rcases max_choice (‖mulAt x (Q x i) q‖-1) 0 with e|e <;> rw [e] at g <;> linarith
    exact m.trans (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp_iff.mpr (by positivity)))

public lemma stride (x : ℝ) (q : ℕ) (a : 0 < i) :
    ‖dyn x (q+i-1)‖ = ‖mulAt x (Q x i) q‖ * ‖dyn x (i-1)‖ := by
  rw [Nat.add_sub_assoc a,dyn_add,norm_mul,(state _ _ _).2.deriv,crit_Q,
    Nat.sub_add_cancel a,mulAt]

@[expose] public def toll (x : ℝ) (q k : ℕ) := if k=1 then 0 else 6-|Q x (q*k)|

public lemma toll_bound (x : ℝ) (q k : ℕ) : toll x q k ≤ 6 := by
  unfold toll
  split <;> linarith [abs_nonneg (Q x (q*k))]

public lemma toll_step (r : Row x q) (s : FullRun x q m) (a : 1 ≤ k) (l : k < m+2) :
    toll x q k + |Q x (q+q*k)-Q x (q*k)| ≤ toll x q (k+1) := by
  rw [toll,toll,ite_eq_right (by omega : k+1 ≠ 1)]
  split
  · rw [Nat.mul_succ,add_comm (q*k)]
    have h := r.infinite.infinite.exceptional_mem.1
    linarith [abs_sub (Q x (q+q*k)) (Q x (q*k)),Q_small h (q+q*k),Q_small h (q*k)]
  · rw [distance_step r s (by omega) l]
    linarith

public lemma blocks (r : Row x q) (s : FullRun x q m)
    (g : Expansion q (clearance q) B T) (l : k ≤ m+1) :
    3/86 * B^k ≤ Real.exp (T*toll x q (k+1)) * ‖dyn x (q*(k+1)-1)‖ := by
  induction k with
  | zero =>
    simp only [pow_zero,mul_one,zero_add,toll,ite_true,mul_zero,Real.exp_zero,one_mul]
    have v := mul_le_mul_of_nonneg_right (Q_small r.infinite.infinite.exceptional_mem.1 q)
      (norm_nonneg (dyn (x:ℂ) (q-1)))
    linarith [r.derivative.1]
  | succ k ih =>
    have p := r.pos
    have d : 0 < B := zero_lt_one.trans g.factor
    have a : 0 < q*(k+1) := Nat.mul_pos p (Nat.succ_pos _)
    have u : q+q*(k+1) ≤ q*(m+2) := by
      rw [add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have b := g.growth _ _ _ r (separated r s) a u
    have t := mul_le_mul (ih (by omega)) b d.le (by positivity)
    rw [pow_succ,← mul_assoc]
    refine t.trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add,← mul_add,Nat.mul_succ q (k+1),
      add_comm (q*(k+1)) q,stride _ _ a,mul_comm ‖dyn _ _‖]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (toll_step (k := k+1) r s (by omega) (by omega)) g.cost.le)) (by positivity)

end
end MandelbrotArea.Periods.Renorm.Kneading
