module

public import MandelbrotArea.TraceRescaling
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
# Finite formula for the Laurent residue of each trace

At a fixed parameter a we compute u^n times the trace at a+u.
Each critical polynomial has only simple roots, so one divided difference
per derivative factor suffices, even at centers of smaller period.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def factor (a : ℂ) (i : ℕ) (u : ℂ) :=
  if critical i a = 0 then (dslope (critical i) a (a+u))⁻¹
  else u * (critical i (a+u))⁻¹

@[expose] public def scaled (a : ℂ) (u : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (2:ℂ)⁻¹ * factor a n u * scaled a u n

@[expose] public def numerator (n : ℕ) (a u : ℂ) :=
  extract n (scaled a u)

/-- The coefficient of (c-a)^(-1) in the Laurent expansion of the n-th trace. -/
@[expose] public def residue (n : ℕ) (a : ℂ) :=
  if n = 0 then (0:ℂ) else coeff (numerator n a) (n-1)

public lemma factor_analytic (a : ℂ) (i : ℕ) : AnalyticAt ℂ (factor a i) 0 := by
  have h : AnalyticAt ℂ (fun z ↦ a+z) 0 := analyticAt_const.fun_add analyticAt_id
  have p := (critical_entire i).analyticAt a
  unfold factor
  by_cases e : critical i a = 0
  · simp only [e,ite_eq_left]
    exact (p.dslope.comp_of_eq h (add_zero a)).fun_inv (by
      rw [comp_apply,add_zero,dslope_same]; exact center_simple e)
  simp only [ite_eq_right e]
  exact analyticAt_id.fun_mul ((p.comp_of_eq h (add_zero a)).fun_inv (by simpa using e))

public lemma factor_off (a : ℂ) (i : ℕ) (v : z ≠ 0) :
    factor a i z = z * (critical i (a+z))⁻¹ := by
  unfold factor
  split
  · next e =>
    rw [dslope_of_ne _ (show a+z ≠ a by simpa),slope_def_field,e,sub_zero,
      add_sub_cancel_left,inv_div,div_eq_mul_inv]
  · rfl

public lemma scaled_analytic (a : ℂ) (i : ℕ) :
    AnalyticAt ℂ (fun u ↦ scaled a u i) 0 := by
  induction i with
  | zero => exact analyticAt_const
  | succ i ih => exact (analyticAt_const.fun_mul (factor_analytic a i)).fun_mul ih

public lemma scaled_off (a : ℂ) (i : ℕ) (v : z ≠ 0) :
    scaled a z i = z^i * (dyn (a+z) i)⁻¹ := by
  induction i with
  | zero => simp [scaled,dyn,orbit]
  | succ i ih =>
    rw [scaled,factor_off a i v,ih,dyn_succ,mul_inv,mul_inv,pow_succ]
    ring

public lemma numerator_analytic (n : ℕ) (a : ℂ) :
    AnalyticAt ℂ (numerator n a) 0 :=
  extract_analytic (B:=scaled a) (fun _ ↦ rfl) (scaled_analytic a) n

public lemma numerator_off (n : ℕ) (a : ℂ) (v : z ≠ 0) :
    numerator n a z = z^n * trace n (a+z) :=
  extract_off (d:=scaled a z) rfl (fun j ↦ scaled_off a j v) n

end
end MandelbrotArea.Periods.Susceptibility
