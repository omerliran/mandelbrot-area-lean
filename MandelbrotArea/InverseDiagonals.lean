module

public import MandelbrotArea.BranchJacobian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
Two rational diagonals for one inverse function

The diagonal of the first kernel gives coefficients of the derivative.
The second gives coefficients of the inverse itself shifted by one.
Their product carries the area factor n+1 without any integration.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Reversion

@[expose] public def derivativeKernel (C Φ : Plane) :=
  resolvent C (pivot C) (fun _ _ ↦ 1) Φ

@[expose] public def valueKernel (C Φ : Plane) :=
  resolvent C (jacobian C Φ) Φ Φ

public structure Inverse (C Φ : Plane) (τ g : ℂ → ℂ) : Prop extends Implicit C τ where
  weight : Poly Φ
  nonzero : Φ 0 0 ≠ 0
  analytic : AnalyticAt ℂ g 0
  eq : ∀ᶠ x in 𝓝 0, g (x*Φ x (τ x)) = g 0+x

namespace Inverse

variable {C Φ : Plane} {τ g : ℂ → ℂ} (h : Inverse C Φ τ g)
include h

public lemma unit : Φ 0 (τ 0) ≠ 0 := by rw [h.zero]; exact h.nonzero

public lemma reciprocal : ∀ᶠ x in 𝓝 0, dslope g 0 (x*Φ x (τ x)) = (Φ x (τ x))⁻¹ := by
  have t := h.weight.along h.regular
  have a : AnalyticAt ℂ (fun x ↦ dslope g 0 (x*Φ x (τ x))) 0 :=
    h.analytic.dslope.comp_of_eq (analyticAt_id.fun_mul t) (zero_mul _)
  refine (a.frequently_eq_iff_eventually_eq (t.fun_inv h.unit)).mp (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds h.eq,
    nhdsWithin_le_nhds (t.continuousAt.eventually_ne h.unit)] with x x0 e v
  have y := sub_smul_dslope g 0 (x*Φ x (τ x))
  rw [e,sub_zero,smul_eq_mul,add_sub_cancel_left] at y
  have ne : x ≠ 0 := x0
  exact mul_left_cancel₀ (mul_ne_zero ne v) (by rw [y,mul_assoc,mul_inv_cancel₀ v,mul_one])

public theorem derivative (n : ℕ) :
    diagonal (derivativeKernel C Φ) n = (n+1:ℂ) * coeff g (n+1) := by
  rw [derivativeKernel,h.extract h.polynomial.pivot Poly.one one_ne_zero h.weight h.nonzero n,
    Reversion.invert (h.weight.along h.regular) h.unit h.analytic (G:=fun x ↦ g 0+x) h.eq]
  apply coeff_congr
  filter_upwards [h.pivot_ne] with x p
  rw [((hasDerivAt_id' x).const_add (g 0)).deriv,one_mul,one_mul,inv_pow]
  exact div_mul_cancel_left₀ p _

public theorem shifted (n : ℕ) : diagonal (valueKernel C Φ) n = coeff g (n+1) := by
  rw [valueKernel,h.extract (h.polynomial.jacobian h.weight)
      h.weight h.nonzero h.weight h.nonzero n,
    ← Reversion.divided h.analytic,
    ← Reversion.change (h.weight.along h.regular) h.unit h.analytic.dslope]
  apply coeff_congr
  filter_upwards [h.pivot_ne,h.jac h.weight,h.reciprocal] with x p e r
  rw [r,← e,mul_div_mul_left _ _ p,div_eq_mul_inv,mul_inv,inv_pow]
  ring

end Inverse

end
end MandelbrotArea.Diagonal
