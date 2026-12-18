module

public import MandelbrotArea.TreeInversePolynomial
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
# Taylor series for the rational kernel and the reciprocal determinant
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

/-- Taylor series at the origin, in the complex parameter of the series. -/
@[expose] public def atOrigin (f : ℂ → ℂ) := PowerSeries.mk (MandelbrotArea.coeff f)

public lemma origin_congr (e : f =ᶠ[𝓝 0] g) : atOrigin f = atOrigin g :=
  congrArg PowerSeries.mk (funext (coeff_congr e))

public lemma origin_one : atOrigin (fun _ ↦ 1) = 1 := by
  ext i
  rw [atOrigin,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  rcases i with _|i
  · simp [Reversion.zero]
  · simp [MandelbrotArea.coeff,iteratedDeriv_const]

public lemma origin_mul (v : AnalyticAt ℂ f 0) (d : AnalyticAt ℂ g 0) :
    atOrigin (fun z ↦ f z * g z) = atOrigin f * atOrigin g := by
  ext i
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [atOrigin,PowerSeries.coeff_mk,MandelbrotArea.coeff_mul v d]

public lemma origin_inv (v : AnalyticAt ℂ f 0) (e : f 0 ≠ 0) :
    atOrigin (fun z ↦ (f z)⁻¹) = (atOrigin f)⁻¹ := by
  have m : (fun z ↦ (f z)⁻¹ * f z) =ᶠ[𝓝 0] (fun _ ↦ 1) :=
    (v.continuousAt.eventually_ne e).mono fun _ h ↦ inv_mul_cancel₀ h
  have q := origin_congr m
  rw [origin_one,origin_mul (v.fun_inv e) v] at q
  have d : constantCoeff (atOrigin f) ≠ 0 := by
    rw [atOrigin,constantCoeff_mk,Reversion.zero]
    exact e
  apply_fun (· * (atOrigin f)⁻¹) at q
  rwa [mul_assoc,mul_comm (atOrigin f),PowerSeries.inv_mul_cancel _ d,mul_one,one_mul] at q

public lemma origin_scale (v : AnalyticAt ℂ f 0) (c : ℂ) :
    atOrigin (fun z ↦ c*f z) = C c * atOrigin f := by
  ext i
  rw [coeff_C_mul]
  simp only [atOrigin,PowerSeries.coeff_mk,Reversion.scale v]

public lemma origin_remove (p : ℕ) (c : ℂ) :
    atOrigin (fun z ↦ 1 - z^p/c) = remove p c := by
  have k : AnalyticAt ℂ (fun z : ℂ ↦ z^p) 0 := analyticAt_id.fun_pow _
  have l : atOrigin (fun z : ℂ ↦ z^p) = X^p := by
    ext j
    rw [atOrigin,PowerSeries.coeff_mk,MandelbrotArea.coeff,iteratedDeriv_fun_pow_zero,coeff_X_pow]
    split
    · next h =>
      subst j
      exact div_self (by exact_mod_cast (Nat.factorial_pos p).ne')
    · simp_all
  have e : (fun z : ℂ ↦ 1-z^p/c) = fun z ↦ 1 + -c⁻¹*z^p :=
    funext fun z ↦ by simp [div_eq_mul_inv,mul_comm,sub_eq_add_neg]
  have w : atOrigin (fun z ↦ 1 + -c⁻¹*z^p) =
      atOrigin (fun _ ↦ 1) + atOrigin (fun z ↦ -c⁻¹*z^p) := by
    ext i
    rw [map_add]
    simp only [atOrigin,PowerSeries.coeff_mk,MandelbrotArea.coeff_add analyticAt_const
      (analyticAt_const.fun_mul k)]
  rw [e,w,origin_one,origin_scale k,l,map_neg,neg_mul,← sub_eq_add_neg,
    remove,mul_comm]

public lemma origin_determinant (x : ↑centers) :
    atOrigin (determinant x.val) = series x.val :=
  congrArg PowerSeries.mk (funext (finite_coeff x))

open Renorm

public lemma origin_regular (s : InfiniteReturns c) :
    atOrigin (determinant c) = series c :=
  congrArg PowerSeries.mk (funext (determinant_coeff s))

public theorem origin_mass (s : InfiniteReturns c) (i : ℕ) :
    MandelbrotArea.coeff (fun t ↦ (determinant c t)⁻¹) i = treeMass i c := by
  have h := origin_inv (determinant_analytic s 0 (mem_ball_self one_pos))
    (by rw [determinant_zero]; exact one_ne_zero)
  rw [origin_regular s] at h
  exact (PowerSeries.coeff_mk _ _).symm.trans (congrArg (cf i) h)

end
end MandelbrotArea.Periods.Susceptibility
