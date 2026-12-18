module

public import MandelbrotArea.LocalFactors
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
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic derivative of a unit formal series

The coefficient recurrence uses finite arithmetic and preserves removability
in any auxiliary complex variable.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

@[expose] public def euler (F : PowerSeries ℂ) := X * derivative F
@[expose] public def logEuler (F : PowerSeries ℂ) := euler F * F⁻¹

public lemma euler_coeff (F : PowerSeries ℂ) (n : ℕ) :
    cf n (euler F) = n * cf n F := by
  cases n with
  | zero => simp [euler,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [euler,← pow_one (X : PowerSeries ℂ),coeff_X_pow_mul,coeff_derivative,Nat.cast_succ,
      mul_comm]

public lemma euler_eq (h : constantCoeff F ≠ 0) :
    logEuler F * F = euler F := by
  rw [logEuler,mul_assoc,PowerSeries.inv_mul_cancel F h,mul_one]

public theorem logEuler_product (a : constantCoeff F ≠ 0) (b : constantCoeff G ≠ 0) :
    logEuler (F*G) = logEuler F + logEuler G := by
  have t : derivative (F*G) = F * derivative G + G * derivative F :=
    derivative.leibniz _ _
  rw [logEuler,euler,t,PowerSeries.mul_inv_rev,logEuler,logEuler,euler,euler]
  linear_combination (X * derivative F * F⁻¹) * PowerSeries.inv_mul_cancel G b
    + (X * derivative G * G⁻¹) * PowerSeries.inv_mul_cancel F a

public theorem logEuler_rec (h : constantCoeff F = 1) (n : ℕ) :
    cf n (logEuler F) =
      n * cf n F - ∑ i ∈ Finset.range n, cf i (logEuler F) * cf (n-i) F := by
  have a := congrArg (cf n) (euler_eq (F:=F) (by rw [h]; exact one_ne_zero))
  rw [euler_coeff,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Nat.sub_self,coeff_zero_eq_constantCoeff,h,mul_one] at a
  exact eq_sub_of_add_eq (by rw [add_comm]; exact a)

public theorem logEuler_removable {U : ℂ → PowerSeries ℂ}
    (s : ∀ z, constantCoeff (U z) = 1) (t : ∀ n, Removable fun z ↦ cf n (U z)) (n : ℕ) :
    Removable fun z ↦ cf n (logEuler (U z)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    conv => arg 1; ext z; rw [logEuler_rec (s z)]
    refine ((regular analyticAt_const).mul (t n)).sub (removable_sum _
      (fun i z ↦ cf i (logEuler (U z)) * cf (n-i) (U z)) ?_)
    intro i m
    exact (ih i (Finset.mem_range.mp m)).mul (t _)

end
end MandelbrotArea.Periods.Susceptibility
