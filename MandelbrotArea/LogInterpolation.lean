module

public import MandelbrotArea.LogVariation
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Complex interpolation in a logarithmic coordinate. All the moving marks
stay distinct where the two-variable lifting argument will be used.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

variable {w : ℂ}

lemma interp {A B C : ℂ} {M : ℝ} (p : 10000 * ‖B-A‖ ≤ M)
    (q : 10000 * ‖B+C-A‖ ≤ M) (v : ‖w‖ < 2) :
    2000 * ‖B+w*C-A‖ ≤ M := by
  have h := norm_sub_le (B+C-A) (B-A)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at h
  rw [show B+w*C-A = B-A+w*C by ring]
  have u := norm_add_le (B-A) (w*C)
  rw [norm_mul] at u
  linarith [mul_le_mul_of_nonneg_right v.le (norm_nonneg C)]

public theorem avoid_exp (u : AnalyticOnNhd ℂ f (ball a r)) (y : 0 < r)
    (l : AnalyticOnNhd ℂ H (ball a r)) (b : H a = 0)
    (p : ∀ z ∈ ball a r, exp (f z) ≠ 1)
    (q : ∀ z ∈ ball a r, exp (f z + H z) ≠ 1)
    (d : 1 ≤ ‖exp (-f a)-1‖) (ht : t ∈ ball a (safe r)) (v : ‖w‖ < 2) :
    exp (f t + w*H t) ≠ 1 := by
  have m := slow (u.fun_add l) y q ht
  rw [b,add_zero] at m
  have j := interp (slow u y p ht) m v
  intro e
  have k : (f t + w * H t).re = 0 := by
    have h := congrArg norm e
    rwa [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] at h
  have z := Complex.abs_re_le_norm (f t + w * H t - f a)
  rw [Complex.sub_re,k,zero_sub,abs_neg] at z
  have g := Complex.norm_exp_sub_one_le
    (show ‖f t + w * H t - f a‖ ≤ 1 from by linarith)
  rw [sub_eq_add_neg _ (f a),Complex.exp_add,e,one_mul,← sub_eq_add_neg] at g
  linarith

public lemma bounded_step (u : AnalyticOnNhd ℂ f (ball a r)) (y : 0 < r)
    (p : ∀ z ∈ ball a r, ‖exp (f z)‖ ≤ 6)
    (ht : t ∈ ball a (safe r)) :
    10000 * ‖f t - f a‖ ≤ |(f a).re| + 20 := by
  have d : dist t a < r/100000000 := mem_ball.mp ht
  apply le_of_mul_le_mul_left _ y
  linarith [log_control u y p ht,
    mul_le_mul_of_nonneg_right d.le (by positivity : 0 ≤ |(f a).re|+20),
    mul_pos y (by positivity : 0 < |(f a).re|+20)]

public theorem exp_bound (u : AnalyticOnNhd ℂ f (ball a r)) (y : 0 < r)
    (l : AnalyticOnNhd ℂ H (ball a r)) (b : H a = 0)
    (p : ∀ z ∈ ball a r, ‖exp (f z)‖ ≤ 6)
    (q : ∀ z ∈ ball a r, ‖exp (f z + H z)‖ ≤ 6)
    (d : ‖exp (f a)‖ ≤ 4) (ht : t ∈ ball a (safe r)) (v : ‖w‖ < 2) :
    ‖exp (f t + w*H t)‖ ≤ 5 := by
  have m := bounded_step (u.fun_add l) y q ht
  rw [b,add_zero] at m
  have j := interp (bounded_step u y p ht) m v
  have z := Complex.re_le_norm (f t + w * H t - f a)
  rw [Complex.sub_re] at z
  rw [Complex.norm_exp] at d ⊢
  have k := Real.add_one_le_exp (f a).re
  have i : Real.exp (1/10) ≤ 5/4 := by
    have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
      (by decide : (0:ℕ) < 1)
    norm_num at h
    linarith
  rcases le_total 0 (f a).re with s|s
  · rw [abs_of_nonneg s] at j
    refine (Real.exp_le_exp.mpr (show _ ≤ (f a).re + 1/10 by linarith)).trans ?_
    rw [Real.exp_add]
    linarith [mul_le_mul d i (Real.exp_pos _).le (by norm_num)]
  · rw [abs_of_nonpos s] at j
    exact (Real.exp_le_exp.mpr (show _ ≤ 1/10 by linarith)).trans (by linarith)

end
end MandelbrotArea.Rigidity
