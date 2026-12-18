module

public import MandelbrotArea.CircleImpulse
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform Cesàro bound on rotated partial sums

The sequence of states at one phase is the response to an input of
constant modulus. This controls every phase with the same constant.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


public lemma double_state (f : ℕ → ℂ) (a w : Phase) (n : ℕ) :
    state (state f a) w (n+1) = a.val * (state (state f a) w n + state f w n) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    conv_lhs => rw [state,ih]
    rw [state.eq_2 f a,state.eq_2 f w,state.eq_2 (state f a) w]
    ring

public lemma drive_state (D : Distribution) (C : ℝ) (f : ℕ → ℂ) (a : Phase) (n : ℕ) :
    D.drive C (state f a) (n+1) = a.val * (D.drive C (state f a) n + D.drive C f n) := by
  have hs : D.mix (state f a) (n+1) = a.val * (D.mix (state f a) n + D.mix f n) := by
    unfold Distribution.mix
    rw [← (D.mix_sum _ _).tsum_add (D.mix_sum _ _),← tsum_mul_left]
    apply tsum_congr
    intro w
    rw [double_state]
    ring
  unfold Distribution.drive
  rw [hs,state.eq_2 f a]
  ring

public lemma Impulse.state_input (h : Impulse D C f) (a : Phase) (n : ℕ) :
    ‖D.drive C (state f a) n‖ ≤ C := by
  induction n with
  | zero => simpa [D.drive_zero,state] using h.pos.le
  | succ n ih =>
    rw [drive_state,norm_mul,a.property,one_mul]
    cases n with
    | zero => rw [h.input,D.drive_zero,state,mul_zero,zero_add,Complex.norm_real,
        Real.norm_of_nonneg h.pos.le]
    | succ n => rwa [h.free,add_zero]

public theorem response_bound (p : D.mass < C) (b : ∀ n, ‖D.drive C g n‖ ≤ C) (n : ℕ) :
    (∑ j ∈ Finset.range n, ‖g j‖^2) ≤ n * (C / (C-D.mass))^2 := by
  have e := sub_pos.mpr p
  have aux (m : ℕ) : 2 * (C-D.mass) * D.energy g m +
      (C-D.mass)^2 * (∑ j ∈ Finset.range m, ‖g j‖^2) ≤ m * C^2 := by
    induction m with
    | zero => simp [D.energy_zero]
    | succ m ih =>
      have q : (D.drive C g m * conj (g m)).re ≤ C * ‖g m‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul,RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (b m) (norm_nonneg _)
      rw [Finset.sum_range_succ,Nat.cast_succ]
      have t := mul_le_mul_of_nonneg_left q e.le
      have v := congrArg (fun u : ℝ ↦ 2 * (C-D.mass) * u) (D.balance C g m)
      linarith only [ih,t,v,sq_nonneg ((C-D.mass)*‖g m‖ - C)]
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact (le_add_of_nonneg_left (mul_nonneg (by positivity) (D.energy_nonneg g n))).trans
    (aux n)

public theorem Impulse.uniform (h : Impulse D C f) (a : Phase) (n : ℕ) :
    (∑ j ∈ Finset.range n, ‖state f a j‖^2) ≤ n * (C / (C-D.mass))^2 :=
  response_bound h.gap (h.state_input a) n

end
end MandelbrotArea.Periods.Resolvent
