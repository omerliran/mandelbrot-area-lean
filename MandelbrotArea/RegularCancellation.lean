module

public import MandelbrotArea.RegularKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact cancellation of every nonzero shift

For nonzero displacement the partial fractions contain an odd
difference. Sum it over finite intervals before passing to the limit.
The zero displacement instead gives the cotangent derivative.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open Finset

public theorem row_sum (t : ℤ) : Summable (row t) :=
  even_sum.of_nonneg_of_le (fun k ↦ (row_cost _ k).1) (fun k ↦ (row_cost _ k).2)

public theorem cross_sum (t : ℤ) : Summable (cross t) :=
  even_sum.of_nonneg_of_le (fun k ↦ (cross_cost _ k).1) (fun k ↦ (cross_cost _ k).2)

private lemma partial_fraction (t k : ℕ) (d : 0 < t) :
    row t k - 2*cross t k =
      (2*even (point k) - paired even 1 t k + paired odd (-1) t k / (2*t)) /
        (2*((2*(t:ℝ))^2+1)) := by
  unfold row cross paired even odd
  push_cast
  have m : 0 < (t:ℝ) := by exact_mod_cast d
  field_simp
  ring

private lemma shifted (t : ℕ) (d : 0 < t) :
    HasSum (fun k ↦ row (t:ℤ) k - 2*cross (t:ℤ) k) 0 := by
  rw [((row_sum t).sub ((cross_sum t).mul_left 2)).hasSum_iff_tendsto_nat]
  have s := ((even_sum.hasSum.mul_left 2).sub (pair_even t)).tendsto_sum_nat
  have h := (s.add ((pair_odd t).div_const (2*t:ℝ))).div_const (2*((2*(t:ℝ))^2+1))
  simp_rw [fun k ↦ partial_fraction t k d,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.sum_div]
  simpa only [sub_self,zero_div,add_zero] using h

public theorem evaluate (t : ℤ) :
    HasSum (fun k ↦ row t k - 2*cross t k) (if t=0 then factor else 0) := by
  split_ifs with e
  · subst t
    refine constant_sum.congr_fun fun k ↦ ?_
    unfold row cross point
    push_cast
    simp only [mul_zero,zero_pow (by decide : 2≠0),zero_add,one_mul,sub_zero,add_zero]
    field_simp
    ring
  · refine (shifted t.natAbs (Int.natAbs_pos.mpr e)).congr_fun ?_
    intro k
    rcases Int.natAbs_eq t with u|u
    · rw [← u]
    · have a : (t.natAbs:ℤ) = -t := by omega
      rw [a,row,row,cross,cross,Int.cast_neg,mul_neg,sub_neg_eq_add,← sub_eq_add_neg,neg_sq,
        mul_comm ((point k+2*t)^2+1)]

end
end MandelbrotArea.PositiveZeta
