module

public import MandelbrotArea.ErrorSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Simultaneous control of both derivatives

The same bound on the normalized error sum yields a uniform exponential
factor. No per-step expansion assumption enters this argument.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Return
noncomputable section

@[expose] public def factor (a : ℂ) (r t : ℝ) (n : ℕ) :=
  Real.exp (2*errorSum a r t n)

namespace Small
variable {a : ℂ} {r t : ℝ} {i n : ℕ} (s : Small a r t n)
include s

public lemma one (i : ℕ) : 1 ≤ factor a r t i :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (s.sum_nn i))

public lemma cap : factor a r t n ≤ 8 := by
  have h := (Real.exp_lt_exp.mpr (by linarith [s.bound] : 2*errorSum a r t n < 1+1))
  rw [Real.exp_add] at h
  unfold factor
  nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]

private lemma accumulate (g : ℕ → ℝ) (z : g 0 ≤ t)
    (step : ∀ i < n, g i ≤ scale a t i * factor a r t i →
      g (i+1) ≤ scale a t (i+1)*factor a r t i +
        2*(scale a t i + linear a r i)^2*factor a r t i) :
    g n ≤ scale a t n * factor a r t n := by
  suffices ∀ j ≤ n, g j ≤ scale a t j * factor a r t j from this _ le_rfl
  intro j
  induction j with
  | zero => simp [scale,dyn,orbit,factor,errorSum,z]
  | succ j ih =>
    intro l
    refine (step j l (ih (by omega))).trans ?_
    have u := Real.add_one_le_exp (2*increment a r t j)
    have d := mul_le_mul_of_nonneg_left u
      (mul_nonneg (s.pos l).le ((show (0:ℝ) ≤ 1 by norm_num).trans (s.one j)))
    rw [s.inc_eq l,show factor a r t (j+1) =
        factor a r t j * Real.exp (2*increment a r t j) by
      rw [factor,sum_succ,mul_add,Real.exp_add,factor]]
    linarith

public lemma growth_control : growth a r n ≤ ‖dyn a n‖*factor a r t n := by
  apply (mul_le_mul_iff_right₀ s.tp).mp
  rw [← mul_assoc]
  apply s.accumulate (fun i ↦ t*growth a r i) (by simp [growth])
  intro i l h
  have b := (s.previous l.le).movement_le
  have p := s.pos l.le
  have w := s.linear_nn i
  have u := s.one i
  have d : t*growth a r i ≤ (scale a t i + linear a r i)*factor a r t i := by
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have nn := (norm_nonneg _).trans (growth_bound (show dist a a ≤ r by simpa using s.rp.le) i)
  have v := mul_le_mul b d (mul_nonneg s.tp.le nn) (add_nonneg p.le w)
  have k := mul_le_mul_of_nonneg_left h (norm_nonneg (critical i a))
  rw [growth,scale_succ]
  linarith

public lemma variation_control :
    scale a t n + r*variation a r n ≤ scale a t n * factor a r t n := by
  apply s.accumulate (fun i ↦ scale a t i+r*variation a r i)
    (by simp [scale,dyn,orbit,variation])
  intro i l h
  have b := (s.previous l.le).movement_le
  have p := s.pos l.le
  have w := s.linear_nn i
  have u := s.one i
  have d : linear a r i+r*variation a r i ≤ (scale a t i+linear a r i)*factor a r t i := by
    linarith [le_mul_of_one_le_right w u]
  have nn := (norm_nonneg _).trans (variation_bound (show dist a a ≤ r by simpa using s.rp.le) i)
  have v := mul_le_mul b d (add_nonneg w (mul_nonneg s.rp.le nn)) (add_nonneg p.le w)
  have k := mul_le_mul_of_nonneg_left h (norm_nonneg (critical i a))
  rw [variation,scale_succ]
  unfold linear at v ⊢
  linarith

public lemma steep_control (l : linear a r n = 2*scale a t n) :
    r*steep a r n ≤ 144*‖dyn a n‖*scale a t n := by
  have g : growth a r n ≤ 8*‖dyn a n‖ := by
    linarith [s.growth_control,mul_le_mul_of_nonneg_left s.cap (norm_nonneg (dyn a n))]
  have k : r*(‖deriv (critical n) a‖+variation a r n) ≤ 9*scale a t n := by
    unfold linear at l
    linarith [s.variation_control,mul_le_mul_of_nonneg_left s.cap (s.pos le_rfl).le]
  have nn := (norm_nonneg _).trans (variation_bound (show dist a a ≤ r by simpa using s.rp.le) n)
  have d := mul_le_mul g k (mul_nonneg s.rp.le (add_nonneg (norm_nonneg _) nn)) (by positivity)
  rw [steep]
  linarith

end Small

end
end MandelbrotArea.Periods.Return
