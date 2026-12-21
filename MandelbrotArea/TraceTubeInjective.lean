module

public import MandelbrotArea.TraceTubeStop
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Injectivity on the part of the tube with fixed stopping data
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

@[expose] public def radius (h : ℕ) : ℝ := (scale h)^8192

public lemma propagation (p : Confined c x N) (q : Confined c y N) (i : ℕ) (l : i ≤ N) :
    dist ((quad c)^[i] x) ((quad c)^[i] y) ≤ 6^i * dist x y := by
  induction i with
  | zero => simp
  | succ i ih =>
    have w := Nat.le_of_succ_le l
    specialize ih w
    let X := (quad c)^[i] x
    let Y := (quad c)^[i] y
    rw [iterate_succ_apply',iterate_succ_apply',dist_eq_norm,quad,quad,
      add_sub_add_right_eq_sub,sq_sub_sq,
      norm_mul,pow_succ',mul_assoc]
    have v : ‖X + Y‖ ≤ 6 := (norm_add_le _ _).trans
      (by unfold X Y; linarith only [p i w,q i w])
    rw [dist_eq_norm] at ih
    exact mul_le_mul v ih (norm_nonneg _) (by norm_num)

public lemma room (h : ℕ) : 6^(depth h) * radius h ≤ (scale h)^128 := by
  have P : (6:ℝ)^(depth h) ≤ (2^h:ℝ)^8064 := by
    refine (pow_le_pow_left₀ (by norm_num) (show (6:ℝ) ≤ 2^3 by norm_num) _).trans ?_
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold depth; omega)
  have e := scale_pos h
  refine (mul_le_mul_of_nonneg_right P (pow_nonneg e.le 8192)).trans_eq ?_
  rw [show 8192 = 8064+128 by decide,pow_add,← mul_assoc,scale,inv_pow,
    mul_inv_cancel₀ (by positivity),one_mul]

/-- Two distinct starting points in a tube cannot merge before
the first encounter. This is injectivity on the set, with no
convexity or openness requirement on it. -/
public theorem injective (u : m ≤ depth h) (p : Confined c x (depth h)) (q : Confined c y (depth h))
    (g : Clear c x m ((scale h)^128)) (a : dist x z < radius h)
    (b : dist y z < radius h) (e : (quad c)^[m] x = (quad c)^[m] y) : x = y := by
  induction m with
  | zero => exact e
  | succ m ih =>
    apply ih (by omega) (fun i l ↦ g i (by omega))
    rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
    · exact k
    have D := (dist_triangle_right x y z).trans_lt (add_lt_add a b)
    have T := (propagation p q m (by omega)).trans_lt (mul_lt_mul_of_pos_left D
      (by positivity : 0 < (6:ℝ)^m))
    have P := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6)
      (show m ≤ depth h by omega))
    have r := (mul_le_mul_of_nonneg_right P (show 0 ≤ radius h from
      pow_nonneg (scale_pos h).le _)).trans (room h)
    rw [dist_eq_norm,k,sub_eq_add_neg,← neg_add,norm_neg,← two_mul,norm_mul,Complex.norm_two] at T
    have w := g m (Nat.lt_succ_self _)
    rw [k,norm_neg] at w
    linarith only [T,w,r]
end Tube

end
end MandelbrotArea.Periods.Backward
