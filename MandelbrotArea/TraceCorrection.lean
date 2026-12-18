module

public import MandelbrotArea.TraceCoordinate
public import MandelbrotArea.VanishCoefficients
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
The correction from the Nth critical polynomial starts in degree 2^N
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


variable {F : ℂ → ℂ}

public lemma cascade_error (n : ℕ) :
    Vanishes (2^n) (fun z ↦ cascade 2 n z - 1) := by
  refine (Vanishes.iff_coeff ((origin_analytic n).fun_sub analyticAt_const)).mpr ?_
  exact fun _ l ↦ coeff_vanish ((origin_analytic n).fun_sub analyticAt_const)
    (cascade_approx (d:=2) (n:=n)) l

@[expose] public def correction (n : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  cascade 2 n (z*(F z)⁻¹)

namespace Coordinate
variable (u : Coordinate F)
include u

public lemma nonzero : F 0 ≠ 0 := u.start.symm ▸ one_ne_zero

public lemma inverse_chart : AnalyticAt ℂ (fun z ↦ z * (F z)⁻¹) 0 :=
  analyticAt_id.fun_mul (u.analytic.fun_inv u.nonzero)

public lemma correction_analytic (n : ℕ) : AnalyticAt ℂ (correction n F) 0 :=
  (origin_analytic _).comp_of_eq u.inverse_chart (zero_mul _)

public lemma correction_error (n : ℕ) :
    Vanishes (2^n) (fun z ↦ correction n F z - 1) :=
  (cascade_error n).compose u.inverse_chart (zero_mul _)

public lemma polynomial (n : ℕ) :
    reverseOrbit n =ᶠ[𝓝 0] fun z ↦ F z ^ (2^n) * correction n F z := by
  have t : Tendsto (fun z ↦ z * (F z)⁻¹) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using u.inverse_chart.continuousAt.tendsto
  induction n with
  | zero =>
    filter_upwards [u.right,u.analytic.continuousAt.eventually_ne u.nonzero] with z l h
    rw [reverseOrbit,correction,l,pow_zero,pow_one,mul_inv_cancel₀ h]
  | succ n ih =>
    filter_upwards [ih,u.right,t.eventually (ball_mem_nhds _ one_pos),
      u.analytic.continuousAt.eventually_ne u.nonzero] with z e r b h
    have m : z*(F z)⁻¹ ∈ ball (0:ℂ) 1 := b
    have j : shift n = degreeOffset (n+1) := by unfold shift; rw [← offset]; simp
    rw [reverseOrbit,e,correction,correction,cascade_succ m,← cascade_zero m,r,
      show 2^(n+1)-1 = degreeOffset (n+1) from j]
    have p : F z^(2^(n+1)) = (F z^(2^n))^2 := by rw [pow_succ,← pow_mul]
    rw [mul_add,p,mul_pow]
    congr 1
    rw [← p,← offset (n+1),pow_succ,mul_pow,inv_pow]
    field_simp

end Coordinate

end
end MandelbrotArea.Periods.Susceptibility
