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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Splitting the principal part off a quotient by a power
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


/-- The finite negative Laurent part of h(z)/z^n at zero. -/
@[expose] public def polar : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, _ => 0
  | n+1, h, z => h 0 / z^(n+1) + polar n (dslope h 0) z

public lemma polar_analytic (n : ℕ) (h : ℂ → ℂ) (e : z ≠ 0) :
    AnalyticAt ℂ (polar n h) z := by
  induction n generalizing h with
  | zero => exact analyticAt_const
  | succ n ih =>
    exact (analyticAt_const.fun_div (analyticAt_id.fun_pow _) (pow_ne_zero _ e)).fun_add (ih _)

public lemma split_zero (h : ℂ → ℂ) (z : ℂ) : h z = h 0 + z*dslope h 0 z := by
  have t := sub_smul_dslope h 0 z
  rw [sub_zero,smul_eq_mul] at t
  rw [t,add_sub_cancel]

public lemma polar_subtract (p : AnalyticAt ℂ h 0) (n : ℕ) :
    Removable (fun z ↦ h z / z^n - polar n h z) := by
  induction n generalizing h with
  | zero => simpa [polar] using regular p
  | succ n ih =>
    apply (ih p.dslope).congr
    filter_upwards [self_mem_nhdsWithin] with z d
    have a : z ≠ 0 := d
    rw [polar,split_zero h z,pow_succ]
    field_simp
    ring

public lemma geom_coeff (e : w ≠ 0) (n : ℕ) :
    coeff (fun z ↦ (w-z)⁻¹) n = (w^(n+1))⁻¹ := by
  let u := fun z ↦ (w-z)⁻¹
  have p : AnalyticAt ℂ u 0 :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (by simpa using e)
  induction n with
  | zero => simp [Reversion.zero]
  | succ n ih =>
    have a : (fun z ↦ w * u z) =ᶠ[𝓝 0] fun z ↦ 1 + z * u z := by
      filter_upwards [eventually_ne_nhds e.symm] with z b
      have t := sub_ne_zero.mpr b.symm
      unfold u
      field_simp
      ring
    have t := coeff_congr a (n+1)
    rw [Reversion.scale p,coeff_add analyticAt_const
      (show AnalyticAt ℂ (fun z ↦ z * u z) 0 from analyticAt_id.fun_mul p),
      Reversion.shift p,show coeff (fun _ ↦ (1:ℂ)) (n+1) = 0 by
        simp [coeff,iteratedDeriv_const],zero_add] at t
    change coeff u n = _ at ih
    rw [ih] at t
    change coeff u _ = _
    apply mul_left_cancel₀ e
    rw [t,pow_succ _ (n+1),mul_inv]
    field_simp

public lemma polar_coeff (p : AnalyticAt ℂ h 0) (e : w ≠ 0) (n : ℕ) :
    polar (n+1) h w = coeff (fun z ↦ h z * (w-z)⁻¹) n := by
  induction n generalizing h with
  | zero => simp [polar,Reversion.zero,div_eq_mul_inv]
  | succ n ih =>
    have b : AnalyticAt ℂ (fun z ↦ (w-z)⁻¹) 0 :=
      (analyticAt_const.fun_sub analyticAt_id).fun_inv (by simpa using e)
    have t : (fun z ↦ h z * (w-z)⁻¹) = fun z ↦
        h 0 * (w-z)⁻¹ + z * (dslope h 0 z * (w-z)⁻¹) := by
      funext z
      rw [split_zero h z]
      ring
    rw [t,coeff_add (analyticAt_const.fun_mul b)
      (show AnalyticAt ℂ (fun z ↦ z * (dslope h 0 z * (w-z)⁻¹)) 0 from
        analyticAt_id.fun_mul (p.dslope.fun_mul b)),Reversion.scale b,
      Reversion.shift (p.dslope.fun_mul b),geom_coeff e,polar,ih p.dslope,div_eq_mul_inv]

end
end MandelbrotArea.Periods.Susceptibility
