module

public import MandelbrotArea.RadialSumQuadraticHalfPlane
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
# A signed restriction on the actual second derivative at a satellite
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

public theorem remainder_root (h : Contact U V v.val (orderOf v.val) R) :
    0 ≤ (remainder v R 1).re := by
  have b : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_one]
  have y : ContinuousAt (fun z ↦ (remainder v R z).re) 1 :=
    Complex.continuous_re.continuousAt.comp (remainder_regular h).1.continuousAt
  by_contra! e
  obtain ⟨z,a,d⟩ := ((mem_closure_iff_frequently.mp b).and_eventually
    (y.eventually (gt_mem_nhds e))).exists
  exact d.not_ge (remainder_open h a)

public theorem remainder_second (h : Contact U V v.val (orderOf v.val) R) :
    deriv (deriv R) 1 =
      (ratio v:ℂ)*v.val*(1+(ratio v:ℂ)-remainder v R 1) := by
  have a := tangent_ne h
  have d := tangent_deriv h
  have p : (ratio v:ℂ)*v.val = -deriv R 1 := by rw [d,neg_mul,neg_neg]
  rw [remainder,dslope_same (dslope R 1),dslope_same,second_dslope h.regular,p]
  field_simp
  ring

public theorem remainder_bound (h : Contact U V v.val (orderOf v.val) R) :
    (deriv (deriv R) 1*conj v.val).re ≤ ratio v+(ratio v)^2 := by
  have y : v.val * conj v.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit,one_pow,Complex.ofReal_one]
  rw [remainder_second h,mul_right_comm, mul_assoc _ v.val,y,mul_one,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re]
  linarith only [mul_nonneg (ratio_positive v).le (remainder_root h)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
