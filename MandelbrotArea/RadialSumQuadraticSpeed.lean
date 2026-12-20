module

public import MandelbrotArea.RadialSumQuadraticAnnulus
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

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The central logarithmic derivative at a contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn}

/-- Logarithmic derivative of the parent multiplier with respect to the
logarithm of the child multiplier, as a germ at the attachment. -/
@[expose] public def speed (R : ℂ → ℂ) (z : ℂ) :=
  (deriv R (Complex.exp z)*Complex.exp z)/R (Complex.exp z)

public lemma parent_nonzero (h : Contact U V v.val (orderOf v.val) R) :
    v.val ≠ 0 := norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero)

public lemma speed_start (h : Contact U V v.val (orderOf v.val) R) :
    speed R 0 = -(ratio v:ℂ) := by
  rw [speed,Complex.exp_zero,h.attachment,tangent_deriv h,mul_one,
    mul_div_cancel_right₀ _ (parent_nonzero h)]

public lemma speed_analytic (h : Contact U V v.val (orderOf v.val) R) :
    AnalyticAt ℂ (speed R) 0 := by
  have a : AnalyticAt ℂ R (Complex.exp 0) := by rw [Complex.exp_zero]; exact h.regular
  have b : AnalyticAt ℂ Complex.exp 0 := analyticAt_id.cexp
  exact ((a.deriv.comp b).mul b).div (a.comp b) (by
    rw [Complex.exp_zero,h.attachment]
    exact parent_nonzero h)

public theorem speed_slope (h : Contact U V v.val (orderOf v.val) R) :
    deriv (speed R) 0 = -(ratio v:ℂ)*remainder v R 1 := by
  have a : AnalyticAt ℂ R (Complex.exp 0) := by rw [Complex.exp_zero]; exact h.regular
  have b := Complex.hasDerivAt_exp 0
  have c : (R ∘ Complex.exp) 0 ≠ 0 := by
    rw [comp_apply,Complex.exp_zero,h.attachment]
    exact parent_nonzero h
  have d := (((a.deriv.differentiableAt.hasDerivAt.comp 0 b).mul b).div
    (a.differentiableAt.hasDerivAt.comp 0 b) c)
  refine d.deriv.trans ?_
  simp only [comp_apply,Complex.exp_zero,h.attachment,remainder_second h,tangent_deriv h,Pi.mul_apply]
  have e := parent_nonzero h
  field_simp
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
