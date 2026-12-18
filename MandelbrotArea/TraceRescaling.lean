module

public import MandelbrotArea.CriticalTrace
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
# Homogeneity in the formal variable of the inverse derivative series
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

@[expose] public def extract (n : ℕ) (d : ℕ → ℂ) := cf n (logEuler (PowerSeries.mk d))

variable {B : ℂ → ℕ → ℂ} {d : ℕ → ℂ}

public lemma extract_rec (n : ℕ) (p : d 0 = 1) :
    extract n d = n * d n - ∑ j ∈ Finset.range n, extract j d * d (n-j) := by
  unfold extract
  rw [logEuler_rec (by rw [constantCoeff_mk,p])]
  simp only [PowerSeries.coeff_mk]

public lemma extract_analytic (s : ∀ t, B t 0 = 1) (p : ∀ j, AnalyticAt ℂ (fun t ↦ B t j) z)
    (n : ℕ) : AnalyticAt ℂ (fun t ↦ extract n (B t)) z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    conv => arg 2; ext u; rw [extract_rec n (s _)]
    refine (analyticAt_const.fun_mul (p n)).fun_sub (Finset.analyticAt_fun_sum _ ?_)
    exact fun i t ↦ (ih i (Finset.mem_range.mp t)).fun_mul (p _)

public lemma extract_off (s : d 0 = 1) (t : ∀ j, d j = z^j * (dyn c j)⁻¹) (n : ℕ) :
    extract n d = z^n * trace n c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [extract_rec n s,trace_rec,t n,mul_sub,mul_left_comm (z^n),Finset.mul_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i y ↦ ?_)
    have l := Finset.mem_range.mp y
    rw [ih i l,t (n-i),mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le l.le]

public lemma linear_extract (s : d 0 = 1) (t : d 1 = (2:ℂ)⁻¹) (b : ∀ j, d (j+2) = 0) (n : ℕ) :
    extract (n+1) d = -1 / (-2:ℂ)^(n+1) := by
  have l : PowerSeries.mk d = remove 1 (-2) := by
    ext i
    rw [PowerSeries.coeff_mk,remove,map_sub,coeff_mul_C,coeff_X_pow,coeff_one]
    match i with
    | 0 => simp [s]
    | 1 => simp [t]
    | j+2 => simp [b]
  rw [extract,l]
  simpa using contribution (show 0 < 1 by decide) (-2) n

end
end MandelbrotArea.Periods.Susceptibility
