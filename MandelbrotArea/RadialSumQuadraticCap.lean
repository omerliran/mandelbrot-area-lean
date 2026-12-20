module

public import MandelbrotArea.RadialSumQuadraticPower
public import MandelbrotArea.RadialSumQuadraticAdjacent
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
# An upper bound at an attachment from the holomorphic fixed point formula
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

open Susceptibility Polynomial
variable {v : Turn} {a₀ b₀ : ℂ}

public theorem remainder_cost (h : Contact U V v.val (orderOf v.val) R) :
    ∀ᶠ z in 𝓝 (1:ℂ), z ∈ ball (0:ℂ) 1 →
      (period V:ℝ)*(remainder v R z).re ≤ 2^period V := by
  filter_upwards [adjacent_bound h] with z g e
  have k := g e
  have a := power_kernel (zero_lt_one.trans h.many) (h.outside z e) h.unit
    h.primitive.pow_eq_one
  have b : (1+z)/(1-z) = -((z+1)/(z-1)) := by
    rw [add_comm,← neg_sub z 1, div_neg]
  rw [remainder_formula h e,b,sub_neg_eq_add,Complex.add_re,Complex.re_ofReal_mul]
  rw [mul_add,← mul_assoc]
  refine le_trans (add_le_add_left ?_ _) k
  have t : (period V:ℝ)*ratio v*(orderOf v.val:ℝ) = period U := by
    rw [h.periods,Nat.cast_mul]
    linarith only [congrArg (fun y ↦ (period U:ℝ)*y) (ratio_inverse v)]
  have p := ratio_positive v
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (period V:ℝ)*ratio v)).trans_eq
    (by rw [← mul_assoc,t])

/-- The upper bound comes from the other fixed points of the
child iterate. It includes the endpoint of the contact. -/
public theorem remainder_cap (h : Contact U V v.val (orderOf v.val) R) :
    (period V:ℝ)*(remainder v R 1).re ≤ 2^period V := by
  have b : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_one]
  have y : ContinuousAt (fun z ↦ (period V:ℝ)*(remainder v R z).re) 1 :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (remainder_regular h).1.continuousAt)
  by_contra! e
  obtain ⟨z,a,d,f⟩ := ((mem_closure_iff_frequently.mp b).and_eventually
    ((y.eventually (lt_mem_nhds e)).and (remainder_cost h))).exists
  exact d.not_ge (f a)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
