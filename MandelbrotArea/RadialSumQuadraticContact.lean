module

public import MandelbrotArea.RadialSumQuadraticCharts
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

/-!
# The double chain rule at a genuine satellite attachment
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

public lemma tangent_deriv (h : Contact U V v.val (orderOf v.val) R) :
    deriv R 1 = -(ratio v:ℂ)*v.val := by
  have e : 1 < orderOf v.val := v.property
  have p : (orderOf v.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_right_cancel₀ (pow_ne_zero 2 p)
  rw [h.slope,ratio,discount,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,
    Complex.ofReal_natCast]
  field_simp

public lemma contact_gradient (h : Contact U V v.val (orderOf v.val) R) :
    deriv (extended V) =ᶠ[𝓝 1] (deriv (extended U) ∘ R)*deriv R := by
  have t := h.regular
  have a := (at_circle U h.unit.le).eventually_analyticAt
  have b := t.continuousAt
  rw [ContinuousAt,h.attachment] at b
  filter_upwards [h.near.deriv,b.eventually a,t.eventually_analyticAt] with z H Y G
  rw [← H,deriv_comp z Y.differentiableAt G.differentiableAt]
  rfl

public lemma first_contact (h : Contact U V v.val (orderOf v.val) R) :
    deriv (extended V) 1 =
    deriv (extended U) v.val * (-(ratio v:ℂ)*v.val) := by
  rw [(contact_gradient h).eq_of_nhds,Pi.mul_apply,comp_apply,h.attachment,tangent_deriv h]

public theorem second_contact (h : Contact U V v.val (orderOf v.val) R) :
    deriv (deriv (extended V)) 1 =
      deriv (deriv (extended U)) v.val * ((ratio v:ℂ)*v.val)^2 +
        deriv (extended U) v.val * deriv (deriv R) 1 := by
  have a := ((at_circle U h.unit.le).deriv.differentiableAt.hasDerivAt.comp_of_eq
    1 h.regular.differentiableAt.hasDerivAt h.attachment.symm).mul
    (h.regular.deriv.differentiableAt.hasDerivAt)
  rw [(contact_gradient h).deriv_eq,a.deriv,comp_apply,h.attachment,tangent_deriv h]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
