module

public import MandelbrotArea.TraceCorrection
public import MandelbrotArea.LogSlope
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
No low-degree terms are lost in the logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



public lemma power_slope (b : AnalyticAt ℂ f z) (d : f z ≠ 0) (n : ℕ) :
    deriv (fun x ↦ f x ^ n) z = (n:ℂ) * f z ^ n * deriv f z / f z := by
  cases n with
  | zero => simp
  | succ n =>
    rw [(b.differentiableAt.hasDerivAt.fun_pow (n+1)).deriv,Nat.add_sub_cancel,pow_succ]
    field_simp

variable {F : ℂ → ℂ}

namespace Coordinate
variable (u : Coordinate F)
include u

public theorem slope_error (N : ℕ) :
    Vanishes (2^N) (fun z ↦ z * deriv F z - slope N z * F z) := by
  let A := correction N F
  have p : AnalyticAt ℂ A 0 := u.correction_analytic N
  have a : A 0 ≠ 0 := by simp [A,correction]
  have y := Vanishes.euler_factor p (u.correction_error N)
  have t : AnalyticAt ℂ (fun z ↦ -F z / (2^N*A z)) 0 :=
    u.analytic.fun_neg.fun_div (analyticAt_const.fun_mul p) (by simp [a])
  apply (y.times t).of_eventuallyEq
  filter_upwards [u.polynomial N,(u.polynomial N).deriv,slope_eq N,
    u.analytic.eventually_analyticAt,p.eventually_analyticAt,
    u.analytic.continuousAt.eventually_ne u.nonzero,p.continuousAt.eventually_ne a]
    with z g e l b h f₀ a₀
  change deriv (reverseOrbit N) z = deriv (fun x ↦ F x^(2^N)*A x) z at e
  change reverseOrbit N z = F z^(2^N)*A z at g
  rw [e,g,deriv_fun_mul (b.fun_pow _).differentiableAt h.differentiableAt,
    power_slope b f₀] at l
  push_cast at l
  have m := pow_ne_zero (2^N) f₀
  field_simp at l ⊢
  linear_combination l

public theorem slope_power (N n : ℕ) :
    Vanishes (2^N) (fun z ↦ z * deriv (fun y ↦ F y ^ n) z -
      (n:ℂ) * slope N z * F z ^ n) := by
  have y : AnalyticAt ℂ (fun z ↦ n * F z ^ n / F z) 0 :=
    (analyticAt_const.fun_mul (u.analytic.fun_pow _)).fun_div u.analytic u.nonzero
  apply ((u.slope_error N).times y).of_eventuallyEq
  filter_upwards [u.analytic.eventually_analyticAt,u.analytic.continuousAt.eventually_ne u.nonzero]
    with z p t
  rw [power_slope p t]
  field_simp

end Coordinate

end
end MandelbrotArea.Periods.Susceptibility
