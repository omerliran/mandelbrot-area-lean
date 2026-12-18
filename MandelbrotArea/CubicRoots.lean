module

public import MandelbrotArea.CubicInverse
public import MandelbrotArea.CenterSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The three labels and their normalization

The cubic P gives three distinct trace values at multiplier zero.
Bounds on P' and its second coefficient give uniform, rational
majorants for both normalized nonlinear coefficients.
-/

open Filter Set Metric Function MeasureTheory MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

open Polynomial in
@[expose] public def rootPoly : ℂ[X] := X^3 + 2*X^2 + 3*X + 1

@[expose] public def roots : Finset ℂ := rootPoly.roots.toFinset

public abbrev Label := ↥roots

public lemma poly_ne : rootPoly ≠ 0 := by
  intro h
  have t := congrArg (Polynomial.eval 0) h
  norm_num [rootPoly] at t

public lemma mem_roots {z : ℂ} : z ∈ roots ↔ z^3+2*z^2+3*z+1 = 0 := by
  rw [roots,Multiset.mem_toFinset,Polynomial.mem_roots poly_ne]
  simp [Polynomial.IsRoot,rootPoly]

public lemma zeros {z : ℂ} : z ∈ roots ↔ mult z = 0 := by
  rw [mem_roots,mult,param]
  constructor
  · intro t
    linear_combination -8*t
  · intro t
    linear_combination (-1/8)*t

open Polynomial in
public theorem three_labels : Fintype.card Label = 3 := by
  have d : derivative rootPoly = 3*X^2 + 4*X + 3 := by
    norm_num [rootPoly,derivative_pow,derivative_mul]
    rw [map_ofNat,map_ofNat]
    ring
  have h : rootPoly.Separable := by
    unfold Polynomial.Separable
    rw [d]
    refine ⟨-(30*X+31)*C (1/23), (10*X^2+17*X+18)*C (1/23),?_⟩
    unfold rootPoly
    have e : 23 * C (1/23 : ℂ) = 1 := by
      rw [show (23:ℂ[X]) = C 23 by rw [map_ofNat],← map_mul]
      norm_num
    linear_combination e
  change Fintype.card ↥roots = 3
  rw [Fintype.card_coe,roots,Multiset.toFinset_card_of_nodup (nodup_roots h),
    IsAlgClosed.card_roots_eq_natDegree]
  norm_num [rootPoly]
  compute_degree!

namespace Label

variable (a : Label)

@[expose] public def p : ℂ := 3*a.val^2 + 4*a.val + 3
@[expose] public def q : ℂ := 3*a.val+2
@[expose] public def s : ℂ := -8*a.p
@[expose] public def x : ℂ := -a.q/(a.p*a.s)
@[expose] public def y : ℂ := -1/(a.p*a.s^2)
@[expose] public def u : ℂ := -(2*a.val+1)/a.s
@[expose] public def v : ℂ := -2/a.s^2

public lemma p_relation : a.p^2*(a.p+5)=23 := by
  have h := mem_roots.mp a.property
  unfold p
  linear_combination (27*a.val^3+54*a.val^2+81*a.val+49)*h

public lemma p_bound : 9/5 ≤ ‖a.p‖ := by
  have h := congrArg norm a.p_relation
  rw [norm_mul,norm_pow,show ‖(23:ℂ)‖ = 23 by norm_num] at h
  have e := norm_add_le a.p 5
  rw [show ‖(5:ℂ)‖ = 5 by norm_num] at e
  by_contra! lt
  have t := mul_le_mul (pow_le_pow_left₀ (norm_nonneg a.p) lt.le 2)
    (e.trans (add_le_add_left lt.le 5)) (norm_nonneg _) (by norm_num)
  linarith

public lemma p_ne : a.p ≠ 0 := norm_pos_iff.mp (by linarith [a.p_bound])

public lemma s_ne : a.s ≠ 0 := mul_ne_zero (by norm_num) a.p_ne

public lemma q_bound : ‖a.q‖ ≤ 2*‖a.p‖ := by
  have e : a.q^2 = 3*a.p-5 := by unfold p q; ring
  have t := norm_sub_le (3*a.p) 5
  rw [← e,norm_pow,norm_mul,show ‖(3:ℂ)‖ = 3 by norm_num,show ‖(5:ℂ)‖ = 5 by norm_num] at t
  nlinarith [a.p_bound,norm_nonneg a.q]

public lemma small : ‖a.x‖ ≤ 1/7 ∧ ‖a.y‖ ≤ 1/300 := by
  have h := a.p_bound
  have j : 0 < ‖a.p‖ := by linarith
  simp only [x,y,s,norm_div,norm_mul,norm_pow,norm_neg,norm_one,
    show ‖(8:ℂ)‖ = 8 by norm_num]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [a.q_bound]
  · rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5) h 3]

end Label

end
end MandelbrotArea.Three
