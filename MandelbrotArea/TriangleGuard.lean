module

public import MandelbrotArea.PhaseAngle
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform lower bound for the denominator of the triangular decoder
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

@[expose] public def tri (y : ℝ) := y*(y+1)/2

@[expose] public def guard (y : ℝ) := Real.sin (π*y)^2 + Real.cos (π * tri y)^2

public lemma near_zero (v : |x| ≤ 1/2) : 2*|x| ≤ |Real.sin (π*x)| := by
  have p := Real.pi_pos
  have a := Real.mul_le_sin (by positivity : 0 ≤ π*|x|) (by nlinarith : π*|x| ≤ π/2)
  rw [show 2/π * (π*|x|) = 2*|x| by field_simp] at a
  rcases le_total 0 x with l | l
  · rw [abs_of_nonneg l] at *
    exact a.trans (le_abs_self _)
  rw [abs_of_nonpos l,mul_neg π,Real.sin_neg] at a
  rw [abs_of_nonpos l]
  exact a.trans (neg_le_abs _)

public lemma near_int (x : ℝ) : 2*|x - ↑(round x)| ≤ |Real.sin (π*x)| := by
  have h := near_zero (abs_sub_round x)
  conv_rhs => rw [show π*x = π*(x-↑(round x)) + ↑(round x)*π by ring,
    Real.sin_add_int_mul_pi,abs_mul,abs_neg_one_zpow,one_mul]
  exact h

public lemma tri_int (n : ℤ) : |Real.cos (π * tri n)| = 1 := by
  obtain ⟨k,h⟩ := Int.even_mul_succ_self n
  have e : tri n = (k:ℝ) := by
    have v : (n:ℝ)*((n:ℝ)+1) = (k:ℝ)+k := by exact_mod_cast h
    unfold tri
    linarith
  rw [e,mul_comm,Real.cos_int_mul_pi,abs_neg_one_zpow]

public lemma tri_dist (b : 2 ≤ r) (t : |x| ≤ r) :
    1 ≤ |Real.cos (π*tri x)| + 4*r * |Real.sin (π*x)| := by
  let d : ℝ := ↑(round x)
  have a : |x-d| ≤ 1/2 := abs_sub_round x
  have m : |x+d+1| ≤ 4*r := by
    rw [abs_le] at *
    constructor <;> linarith
  have h : |π*tri d - π*tri x| ≤ 8*r * |x-d| := by
    rw [show π*tri d - π*tri x = -(π*(x+d+1)/2 * (x-d)) by unfold tri; ring,
      abs_neg,abs_mul,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos,Real.pi_lt_four]) (abs_nonneg _)
  have q := (Real.abs_cos_sub_cos_le _ _).trans h
  have l := abs_sub_abs_le_abs_sub (Real.cos (π*tri d)) (Real.cos (π*tri x))
  rw [show |Real.cos (π*tri d)| = 1 from tri_int _] at l
  have u : 2*|x-d| ≤ |Real.sin (π*x)| := near_int x
  linarith [mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ r)]

public lemma guard_lower (b : 2 ≤ r) (t : |x| ≤ r) : 1 ≤ guard x * (r^2 * 32) := by
  have h := tri_dist b t
  let c := Real.cos (π*tri x)
  let s := Real.sin (π*x)
  have z : 1 ≤ (|c| + 4*r*|s|)^2 :=
    one_le_pow₀ h
  have m := sq_nonneg (|c| - 4*r*|s|)
  have l := mul_nonneg (by nlinarith : 0 ≤ r^2*32-2) (sq_nonneg c)
  change 1 ≤ (s^2+c^2) * (r^2*32)
  nlinarith only [z,m,l,sq_abs s,sq_abs c,
    congrArg (fun y : ℝ ↦ r^2*y) (sq_abs s)]

end
end MandelbrotArea.AnalyticSum
