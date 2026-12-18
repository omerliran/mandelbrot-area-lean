module

public import MandelbrotArea.OrbitQuotient
public import MandelbrotArea.Transfer
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A family of entire quotients of critical returns

The first return has length q = n+1. The quotient of the (k+1)-st
return by the first extends across every zero of the denominator.
At a center all positive indices have the same derivative.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

@[expose] public def sec (n : ℕ) (c x : ℂ) := secant c (quad c x) c n

@[expose] public def ratio (n : ℕ) : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 1
  | k+1 => fun c ↦ 1 + critical n c*(ratio n k c)^2 *
      sec n c (critical n c * ratio n k c)

public lemma factor (n : ℕ) (z c : ℂ) :
    (quad c)^[n+1] z = critical n c + z^2 * sec n c z := by
  have t := secant_id c (quad c z) c n
  rw [(state _ _ _).1,(state _ _ _).1,quad,add_sub_cancel_right] at t
  rw [iterate_succ_apply,critical_eq,sec,quad]
  linear_combination t

public theorem multiple (n k : ℕ) (c : ℂ) :
    (quad c)^[(n+1)*(k+1)] 0 = critical n c * ratio n k c := by
  induction k with
  | zero => simp [ratio,zero_start]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,factor,ratio]
    ring

public lemma sec_analytic {g : ℂ → ℂ} (h : AnalyticAt ℂ g c) (n : ℕ) :
    AnalyticAt ℂ (fun t ↦ sec n t (g t)) c :=
  (quotients analyticAt_id ((h.pow 2).add analyticAt_id) analyticAt_id n).1

public lemma analytic (n k : ℕ) (c : ℂ) : AnalyticAt ℂ (ratio n k) c := by
  induction k with
  | zero => exact analyticAt_const
  | succ i ih =>
    have t := (critical_entire n).analyticAt c
    exact analyticAt_const.add ((t.mul (ih.pow 2)).mul (sec_analytic (t.mul ih) n))

public theorem at_zero (h : critical n a = 0) (k : ℕ) : ratio n k a = 1 := by
  cases k <;> simp [ratio,h]

public lemma derivative (h : critical n a = 0) (k : ℕ) :
    2*deriv (ratio n (k+1)) a = centerDerivative a n := by
  have b := (critical_entire n).analyticAt a
  have t := analytic n k a
  have s := sec_analytic (b.fun_mul t) n
  have f := (((b.differentiableAt.hasDerivAt.fun_mul (t.differentiableAt.hasDerivAt.fun_pow 2)).fun_mul
    s.differentiableAt.hasDerivAt).const_add 1).deriv
  rw [ratio,f]
  simp only [h,at_zero h,zero_mul,one_pow,mul_one,add_zero,sec,quad,
    zero_pow (show 2 ≠ 0 by decide),zero_add,secant_diag,centerDerivative,dyn]
  ring

end
end MandelbrotArea.Periods.ReturnRatio
