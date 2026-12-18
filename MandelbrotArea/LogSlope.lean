module

public import MandelbrotArea.TraceEndpoints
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
A logarithmic derivative computed from the two finite specializations
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



public lemma reverse_derivative (e : z ≠ 0) (n : ℕ) :
    z * deriv (reverseOrbit n) z = z^(2^n) *
      ((2:ℂ)^n * critical n z⁻¹ - z⁻¹ * deriv (critical n) z⁻¹) := by
  have p : reverseOrbit n =ᶠ[𝓝 z] fun x ↦ x^(degreeOffset n+1) * critical n x⁻¹ := by
    filter_upwards [eventually_ne_nhds e] with x h using reverse_eq h _
  have d : HasDerivAt (fun x ↦ critical n x⁻¹) (deriv (critical n) z⁻¹ * (-1 / z^2)) z :=
    ((critical_entire n z⁻¹).hasDerivAt.comp z ((hasDerivAt_id' z).fun_inv e))
  rw [p.deriv_eq,(((hasDerivAt_id' z).fun_pow _).fun_mul d).deriv,← offset,
    Nat.add_sub_cancel,mul_one]
  have b : ((degreeOffset n + 1 : ℕ):ℂ) = (2:ℂ)^n := by rw [offset]; push_cast; rfl
  rw [b,pow_succ]
  field_simp
  ring

@[expose] public def slope (n : ℕ) (z : ℂ) :=
  1 - atInfinity n 1 z / atInfinity n 2 z

public lemma slope_analytic (n : ℕ) : AnalyticAt ℂ (slope n) 0 :=
  analyticAt_const.fun_sub ((atInfinity_analytic _ _).fun_div (atInfinity_analytic _ _)
    (by rw [atInfinity_zero]; exact one_ne_zero))

public lemma slope_zero (n : ℕ) : slope n 0 = 0 := by
  simp [slope,atInfinity_zero]

public lemma regular_orbit (n : ℕ) : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 →
    ∀ i < n, critical i z⁻¹ ≠ 0 := by
  have t : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ Finset.range n, reverseOrbit i z ≠ 0 :=
    (eventually_all_finset _).mpr fun i _ ↦
      (reverse_analytic i).continuousAt.eventually_ne (by rw [reverse_zero]; exact one_ne_zero)
  filter_upwards [t] with z h u i l
  have w := h i (Finset.mem_range.mpr l)
  rw [reverse_eq u] at w
  exact right_ne_zero_of_mul w

public theorem slope_eq (n : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      z * deriv (reverseOrbit n) z = 2^n * slope n z * reverseOrbit n z := by
  filter_upwards [regular_orbit (n+1)] with z h
  by_cases e : z = 0
  · simp [e,slope_zero]
  have p := h e _ n.lt_succ_self
  have d : dyn z⁻¹ n ≠ 0 :=
    dyn_before_return (fun i v ↦ h e i (v.trans n.lt_succ_self))
  rw [reverse_derivative e,slope,atInfinity_eq _ _ e,atInfinity_eq _ _ e,
    logarithmic d (inv_ne_zero e) p,reverse_eq e,offset]
  field_simp [p]

end
end MandelbrotArea.Periods.Susceptibility
