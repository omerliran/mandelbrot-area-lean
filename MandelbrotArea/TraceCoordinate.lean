module

public import MandelbrotArea.TraceEndpoints
public import MandelbrotArea.InverseChart
public import MandelbrotArea.Coefficients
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
Inverting the exterior coordinate at infinity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}



/-- In reciprocal parameter z the normalized coordinate is z Φ(1/z). -/
public structure Coordinate (F : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ F 0
  start : F 0 = 1
  left : ∀ᶠ z in 𝓝 0, F (z*(cascade 2 0 z)⁻¹) = (cascade 2 0 z)⁻¹
  right : ∀ᶠ z in 𝓝 0, cascade 2 0 (z*(F z)⁻¹) = (F z)⁻¹

public lemma origin_analytic (n : ℕ) : AnalyticAt ℂ (cascade 2 n) 0 :=
  (cascade_analytic (by simp)).analyticAt

public theorem exists_coordinate : ∃ F, Coordinate F := by
  let A := cascade 2 0
  let Y := fun z ↦ z * (A z)⁻¹
  have a : AnalyticAt ℂ A 0 := origin_analytic _
  have p : A 0 = 1 := by simp [A]
  have u := a.fun_inv (by simp [p])
  have v : AnalyticAt ℂ Y 0 := analyticAt_id.fun_mul u
  have t : deriv Y 0 ≠ 0 := by
    unfold Y
    rw [((hasDerivAt_id' _).fun_mul u.differentiableAt.hasDerivAt).deriv]
    simp [p]
  obtain ⟨g,b,e,l,r⟩ := NeutralCycle.scalar v (show Y 0 = 0 by simp [Y]) t
  refine ⟨fun z ↦ (A (g z))⁻¹,u.comp_of_eq b e,by simp [e,p],?_,?_⟩
  · filter_upwards [l] with z w using congrArg (fun x ↦ (A x)⁻¹) w
  filter_upwards [r,(a.comp_of_eq b e).continuousAt.eventually_ne
    (show (A ∘ g) 0 ≠ 0 by simp [e,p])] with z w h
  have y : z * ((A (g z))⁻¹)⁻¹ = g z := by
    change A (g z) ≠ 0 at h
    unfold Y at w
    rw [inv_inv]
    rw [← div_eq_mul_inv] at w
    exact ((div_eq_iff h).mp w).symm
  rw [y,inv_inv]

variable {F : ℂ → ℂ}

public lemma Coordinate.coefficient (t : Coordinate F) (n : ℕ) :
    coeff (fun z ↦ F z ^ n) (n+1) = -(n:ℂ) * b n := by
  let A := cascade 2 0
  have s : AnalyticAt ℂ A 0 := origin_analytic _
  have v : A 0 ≠ 0 := by simp [A]
  have p : AnalyticAt ℂ (fun z ↦ (A z)⁻¹) 0 := s.fun_inv v
  have h := Reversion.invert p (inv_ne_zero v) (t.analytic.fun_pow n)
    (G:=fun z ↦ (A z)⁻¹^n) (t.left.mono fun z l ↦ congrArg (· ^ n) l) n
  have e : (fun z ↦ deriv (fun x ↦ (A x)⁻¹^n) z * ((A z)⁻¹)⁻¹^(n+1)) =ᶠ[𝓝 0]
      fun z ↦ -(n:ℂ) * deriv A z := by
    filter_upwards [s.eventually_analyticAt,s.continuousAt.eventually_ne v] with z a u
    cases n with
    | zero => simp
    | succ k =>
      rw [((a.differentiableAt.hasDerivAt.fun_inv u).fun_pow (k+1)).deriv,inv_inv,
        Nat.add_sub_cancel,inv_pow]
      field_simp
      ring
  have x : coeff A (n+1) = (b n:ℂ) := (a_exterior n).trans (b_correct n).symm
  rw [coeff_congr e,Reversion.scale s.deriv,Reversion.diff,x] at h
  apply mul_left_cancel₀ (show (n+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [h]
  ring

end
end MandelbrotArea.Periods.Susceptibility
