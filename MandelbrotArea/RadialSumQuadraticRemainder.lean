module

public import MandelbrotArea.RadialSumQuadraticError
public import MandelbrotArea.SatelliteJulia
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
# The analytic remainder in the half-plane coordinates at a satellite root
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

public lemma second_dslope (h : AnalyticAt ℂ R 1) :
    deriv (deriv R) 1 = 2*deriv (dslope R 1) 1 := by
  let L := dslope R 1
  have a : AnalyticAt ℂ L 1 := h.dslope
  have t : R = fun z ↦ R 1+(z-1)*L z := by
    funext z
    have s := sub_smul_dslope R 1 z
    rw [smul_eq_mul] at s
    rw [show L = dslope R 1 from rfl,s,add_sub_cancel]
  have e : deriv R =ᶠ[𝓝 1] fun z ↦ L z+(z-1)*deriv L z := by
    filter_upwards [a.eventually_analyticAt] with z hz
    have y := ((((hasDerivAt_id' z).sub_const 1).fun_mul
      hz.differentiableAt.hasDerivAt).const_add (R 1)).deriv
    rw [one_mul,← t] at y
    exact y
  have y := (a.differentiableAt.hasDerivAt.fun_add
    (((hasDerivAt_id' (1:ℂ)).sub_const 1).fun_mul a.deriv.differentiableAt.hasDerivAt)).deriv
  rw [e.deriv_eq,y,sub_self,zero_mul,one_mul,add_zero,two_mul]

/-- The normalized remainder after removal of the forced
point mass in the half-plane coordinates. This definition
also evaluates at the point of contact. -/
@[expose] public def remainder (v : Turn) (R : ℂ → ℂ) (z : ℂ) :=
  1+(ratio v:ℂ)+2*dslope (dslope R 1) 1 z/dslope R 1 z

public lemma ratio_inverse (v : Turn) :
    ratio v*(orderOf v.val:ℝ)^2 = 1 := by
  have e : 1 < orderOf v.val := v.property
  exact div_mul_cancel₀ _ (by positivity)

public lemma tangent_ne (h : Contact U V v.val (orderOf v.val) R) :
    deriv R 1 ≠ 0 := by
  rw [tangent_deriv h]
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ratio_positive v).ne'))
    (norm_pos_iff.mp (by rw [unit_norm]; norm_num))

public lemma slope_ne (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : dslope R 1 z ≠ 0 := by
  have s := sub_smul_dslope R 1 z
  rw [smul_eq_mul,h.attachment] at s
  exact right_ne_zero_of_mul (s.trans_ne (sub_ne_zero.mpr fun a ↦
    (h.outside z e).ne (a ▸ h.unit.symm)))

public theorem remainder_regular (h : Contact U V v.val (orderOf v.val) R) :
    AnalyticAt ℂ (remainder v R) 1 ∧ AnalyticOnNhd ℂ (remainder v R) (ball 0 1) := by
  have b (x : ℂ) (a : AnalyticAt ℂ R x) (d : dslope R 1 x ≠ 0) :
      AnalyticAt ℂ (remainder v R) x :=
    analyticAt_const.add ((analyticAt_const.mul a.dslope.dslope).div a.dslope d)
  exact ⟨b _ h.regular (by rw [dslope_same]; exact tangent_ne h),
    fun z e ↦ b z (h.analytic _ e) (slope_ne h e)⟩

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
