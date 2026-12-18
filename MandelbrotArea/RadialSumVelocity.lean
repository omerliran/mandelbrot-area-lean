module

public import MandelbrotArea.RadialSumWindows
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Recovering an outgoing velocity by arithmetic on the marked orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

variable {F : ℂ → ℂ × ℂ}

@[expose] public def det (c z : ℂ) (p : ℕ) :=
  (tangent c z 1 0 p).1 * (tangent c z 0 1 p).2 -
  (mulAt c z p - 1) * (tangent c z 1 0 p).2

@[expose] public def rate (c z : ℂ) (p : ℕ) :=
  (1 - mulAt c z p) / det c z p

public theorem cramer (n : ℕ) (x : ℂ × ℂ)
    (e : fderiv ℂ (cycleSystem n) (c,z) x = (0,1)) :
    det c z (n+1) * x.1 = 1 - mulAt c z (n+1) := by
  let A := fderiv ℂ (cycleSystem n) (c,z)
  have t : A x = x.1 • A (1,0) + x.2 • A (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  have y := t.symm.trans e
  unfold A at y
  rw [tangent_eq,tangent_eq] at y
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,tangent_zero,mul_one,sub_zero,
    Prod.mk.injEq] at y
  unfold det
  linear_combination (tangent c z 0 1 (n+1)).2 * y.1 - (mulAt c z (n+1)-1) * y.2

public theorem rate_formula (h : 0 < p) (d : mulAt c z p ≠ 1) (u : ShortPath c z p F) :
    det c z p ≠ 0 ∧ deriv (proj F) (mulAt c z p) = rate c z p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  let b := mulAt c z (n+1)
  have e : ∀ᶠ t in 𝓝 b, cycleSystem n (F t) = (0,t) :=
    u.eq.mono fun t y ↦ Prod.ext (sub_eq_zero.mpr ((state _ _ _).1.trans y.1)) y.2
  have t := (cycleSystem_analytic n (c,z)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq b
    u.an.differentiableAt.hasDerivAt u.base.symm
  have y := t.unique (((hasDerivAt_const b (0:ℂ)).prodMk
    (hasDerivAt_id' b)).congr_of_eventuallyEq e)
  have l := cramer n (deriv F b) y
  have m := (hasFDerivAt_fst (𝕜:=ℂ) (p:=F b)).comp_hasDerivAt b
    u.an.differentiableAt.hasDerivAt
  have k : deriv (proj F) b = (deriv F b).1 := m.deriv
  have a : det c z (n+1) ≠ 0 :=
    left_ne_zero_of_mul (l.trans_ne (sub_ne_zero.mpr d.symm))
  exact ⟨a,k.trans ((eq_div_iff a).mpr ((mul_comm _ _).trans l))⟩

end
end MandelbrotArea.Periods.RadialSum
