module

public import MandelbrotArea.RadialSumNonlinear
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
/-!
# Closed evaluation of the affine terms in the radial sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

/-- Contribution after exactly summing the main chart and all affine
transfers, including every depth of the satellite tree. -/
@[expose] public def constantPart := 3*π/8 + π*(apery-1)/(2*(2*fourth-apery))

public lemma denominator : 0 < 2*fourth - apery := sub_pos.mpr discounted

public theorem constant_eq : constantPart = 3*π/8 + π*base/(1-factor) := by
  have p : 0 < fourth := positive
  have v : 0 < 2*fourth-apery := denominator
  have d : 1-factor = (2*fourth-apery)/fourth := by rw [factor]; field_simp; ring
  rw [constantPart,d,base]
  field_simp

public theorem finite_part :
    volume.real attracting = constantPart +
      fourth/(2*fourth-apery) * ∑' U, correction U := by
  have p : 0 < fourth := positive
  have v : 0 < 2*fourth-apery := denominator
  have d : 1-factor = (2*fourth-apery)/fourth := by rw [factor]; field_simp; ring
  rw [correction_total.tsum_eq,constant_eq,d]
  field_simp
  ring

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((constantPart + fourth/(2*fourth-apery) * ∑' U, correction U : ℝ) : ℂ) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  rw [y,← finite_part]

/-- Testing a proposed constant needs only the sum of the nonlinear terms. -/
public theorem criterion (x : ℝ) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2*(x:ℂ) ↔
      HasSum correction ((2*fourth-apery)/fourth * (x-constantPart)) := by
  have p := positive
  have v := denominator
  rw [unweighted,mul_right_inj' (by norm_num : (-2:ℂ) ≠ 0),Complex.ofReal_inj,
    correction_total.summable.hasSum_iff]
  constructor
  · rintro rfl
    field_simp
    ring
  · intro h
    rw [h,← mul_assoc,div_mul_div_cancel₀ v.ne',div_self p.ne',one_mul,add_sub_cancel]

end Affine

end
end MandelbrotArea.Periods.RadialSum
