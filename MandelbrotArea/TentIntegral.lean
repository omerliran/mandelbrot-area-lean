module

public import MandelbrotArea.ElementaryArithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A unit mass on each plateau

The weight vanishes throughout the transition regions of the
continuous decoder. Each tent has height four and width one half.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

@[expose] public def weight (t : ℝ) :=
  4 * max 0 (1 - 4*|triangle (t-1/2)|)

public theorem weight_elementary : Elementary weight := by
  open Elementary in
    exact four.mul (zero.sup (one.sub (four.mul (input.sub half).tri.abs)))

variable {u : ℝ}

public lemma weight_value (n : ℕ) (l : 0 ≤ u) (r : u ≤ 1) :
    weight (n+u) = 4*max 0 (1-4*|u-1/2|) := by
  rw [weight,shifted n l r,abs_mul,abs_neg_one_pow,one_mul]

public lemma weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  unfold weight
  positivity

public lemma weighted (f : ℝ → ℝ) (n : ℕ) (l : 0 ≤ u) (r : u ≤ 1) :
    f (plateau 4 (n+u)) * weight (n+u) = f n * weight (n+u) := by
  rw [weight_value n l r]
  rcases le_or_gt (1-4*|u-1/2|) 0 with h|h
  · rw [max_eq_left h,mul_zero,mul_zero,mul_zero]
  have v := le_abs_self (u-1/2)
  have w := neg_le_abs (u-1/2)
  rw [plateau_eq (by norm_num) (by linarith) (by linarith)]

private lemma local_value (l : 0 ≤ u) (r : u ≤ 1) :
    weight u = 4*max 0 (1-4*|u-1/2|) := by simpa using weight_value 0 l r

open intervalIntegral

private lemma half : (∫ x in (0:ℝ)..1/2, weight x) = 1/2 := by
  have w (a b : ℝ) := weight_elementary.continuous.intervalIntegrable (μ := volume) a b
  have h : EqOn weight (fun _ ↦ 0) (uIcc 0 (1/4)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/4)]
    rintro x ⟨l,r⟩
    rw [local_value l (by linarith),abs_of_nonpos (by linarith),max_eq_left (by linarith),mul_zero]
  have k : EqOn weight (fun x ↦ 16*x - 4) (uIcc (1/4) (1/2)) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4 ≤ 1/2)]
    rintro x ⟨l,r⟩
    rw [local_value (by linarith) (by linarith),abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]
    ring
  rw [← integral_add_adjacent_intervals (w 0 (1/4)) (w _ _),intervalIntegral.integral_congr h,
    intervalIntegral.integral_congr k,intervalIntegral.integral_sub (f := fun x ↦ 16*x) (g := fun _ ↦ 4)
      ((continuous_const.mul continuous_id').intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  norm_num

public theorem weight_period (n : ℕ) :
    (∫ t in Ioc (n:ℝ) (n+1), weight t) = 1 := by
  have w (a b : ℝ) := weight_elementary.continuous.intervalIntegrable (μ := volume) a b
  have h : EqOn (fun x ↦ weight (n+x)) weight (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro x ⟨l,r⟩
    dsimp only
    rw [weight_value n l r,local_value l r]
  have k : EqOn (fun x ↦ weight (1-x)) weight (uIcc 0 (1/2)) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    rintro x ⟨l,r⟩
    dsimp only
    rw [local_value (by linarith) (by linarith),local_value l (by linarith),
      show 1-x-1/2 = -(x-1/2) by ring,abs_neg]
  have a := intervalIntegral.integral_congr (μ := volume) h
  have b := intervalIntegral.integral_congr (μ := volume) k
  rw [integral_comp_add_left,add_zero,integral_of_le (by linarith),←
    integral_add_adjacent_intervals (w 0 (1/2)) (w _ _),half] at a
  rw [integral_comp_sub_left,sub_zero,show (1:ℝ)-1/2=1/2 by norm_num,half] at b
  rw [a,b]
  norm_num

end
end MandelbrotArea.ArithmeticTerm
