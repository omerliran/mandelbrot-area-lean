module

public import MandelbrotArea.OddKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Decay in absolute mass for a nonzero odd shift

The negative part has finite support. Orthogonality therefore turns
the absolute sum into a finite sum, to which we apply Cauchy-Schwarz.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open OddKernel
variable {t : ℤ}

@[expose] public def mass (t : ℤ) : ℝ := ∑' k, ‖kernel t k‖
@[expose] public def cap := (π^2/8)^2 + π^2

public theorem cap_pos : 0 < cap := by unfold cap; positivity
public theorem mass_nonneg (t : ℤ) : 0 ≤ mass t := tsum_nonneg (fun _ ↦ norm_nonneg _)

private lemma diff (t : ℤ) (k : ℕ) :
    (2*(k:ℝ)+1)^2-4*(t:ℝ)^2 =
    (2*k+1-2*t.natAbs)*(2*k+1+2*t.natAbs) := by
  rw [show (t:ℝ)^2 = (t.natAbs:ℝ)^2 by simp [sq_abs]]
  ring

public lemma head (h : t ≠ 0) :
    mass t = -2 * ∑ k ∈ Finset.range t.natAbs, kernel t k := by
  have a := (evaluate t).summable
  have u := tsum_eq_sum (L:=SummationFilter.unconditional ℕ) (f:=fun k ↦ ‖kernel t k‖ - kernel t k) (s:=Finset.range t.natAbs) (fun k b ↦ by
    have p : 2*(t.natAbs:ℝ) ≤ 2*k := by
      exact_mod_cast Nat.mul_le_mul_left 2 (le_of_not_gt (mt Finset.mem_range.mpr b))
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ kernel t k by
      rw [kernel,diff]; exact one_div_nonneg.mpr
        (mul_nonneg (by linarith) (by positivity))),sub_self])
  rw [a.norm.tsum_sub a,(evaluate t).tsum_eq,ite_eq_right h,sub_zero] at u
  rw [mass,u,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k b
  have p : 2*((k:ℝ)+1) ≤ 2*t.natAbs := by
    exact_mod_cast Nat.mul_le_mul_left 2 (show k+1 ≤ t.natAbs from Finset.mem_range.mp b)
  rw [Real.norm_eq_abs,abs_of_nonpos (show kernel t k ≤ 0 by
    rw [kernel,diff]; exact div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))]
  ring

public theorem decay (t : ℤ) : mass t ^ 2 * (t.natAbs+1:ℝ) ≤ cap := by
  by_cases h : t = 0
  · subst t
    simp only [Int.natAbs_zero,Nat.cast_zero,zero_add,mul_one]
    exact (pow_le_pow_left₀ (mass_nonneg _) (bound 0) 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  let n := t.natAbs
  have p : (1:ℝ) ≤ n := by exact_mod_cast Int.natAbs_pos.mpr h
  have y := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1:ℝ)) (kernel t)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at y
  have r := (power_two t).summable.sum_le_tsum (Finset.range n) (fun k _ ↦ sq_nonneg _)
  rw [(power_two t).tsum_eq,ite_eq_right h,show (t:ℝ)^2 = (n:ℝ)^2 by simp [n,sq_abs]] at r
  have b := y.trans (mul_le_mul_of_nonneg_left r (by positivity))
  rw [head h,mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (sq_nonneg (-2))) (by positivity)).trans ?_
  change (-2:ℝ)^2 * (n * (π^2 / (64 * (n:ℝ)^2))) * (n+1:ℝ) ≤ _
  have pn : (0:ℝ) < n := by linarith
  apply le_trans _ (show π^2 ≤ cap from le_add_of_nonneg_left (sq_nonneg _))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg π)]

end
end MandelbrotArea.Factors
