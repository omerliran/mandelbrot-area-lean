module

public import MandelbrotArea.RadialSumCandidateTest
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Arithmetic tests on the required nonlinear correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate

public theorem discount :
    0.88937346467385188280 < (2*Affine.fourth-Affine.apery)/Affine.fourth ∧
    (2*Affine.fourth-Affine.apery)/Affine.fourth < 0.88937346467385188287 := by
  rw [lt_div_iff₀ Affine.positive,div_lt_iff₀ Affine.positive]
  constructor <;> linarith [denominator_bounds.1,denominator_bounds.2,
    fourth_bounds.1,fourth_bounds.2]

public theorem target_bounds :
    -0.0010946134949832023174 < target ∧ target < -0.0010946134949832023172 := by
  rw [show target = -2/1625*((2*Affine.fourth-Affine.apery)/Affine.fourth) by
    unfold target; ring]
  constructor <;> linarith [discount.1,discount.2]

public theorem correction_bounds (h : Fits (volume.real attracting)) :
    0.00109460719 < -(∑' U, Affine.correction U) ∧
    -(∑' U, Affine.correction U) < 0.00109461680 := by
  have e : -(∑' U, Affine.correction U) =
      (2*Affine.fourth-Affine.apery)/Affine.fourth *
        (Affine.constantPart - volume.real attracting) := by
    have p := Affine.positive
    have b := Affine.denominator
    rw [Affine.finite_part]
    field_simp
    ring
  rw [e]
  have t : 0 < Affine.constantPart - volume.real attracting := by
    linarith [constant_bounds.1,h.2]
  have u := div_pos Affine.denominator Affine.positive
  have l : 0.00123076214362 ≤ Affine.constantPart - volume.real attracting := by
    linarith [constant_bounds.1,h.2]
  have r : Affine.constantPart - volume.real attracting ≤ 0.00123077294363 := by
    linarith [constant_bounds.2,h.1]
  constructor
  · refine lt_of_lt_of_le (b:=0.88937346467385188280 * 0.00123076214362) (by norm_num) ?_
    exact mul_le_mul discount.1.le l (by norm_num) u.le
  · refine lt_of_le_of_lt (b:=0.88937346467385188287 * 0.00123077294363) ?_ (by norm_num)
    exact mul_le_mul discount.2.le r t.le (by norm_num)

public theorem correction_rational {p q : ℤ} (hq : 0 < q)
    (h : Fits (volume.real attracting)) (hr : -(∑' U, Affine.correction U) = (p:ℝ)/q) :
    14617 ≤ q := by
  apply farey (a:=7) (b:=6395) (c:=9) (d:=8222) (p:=p)
    (by decide) (by decide) hq (by decide)
  · rw [← hr]
    exact lt_trans (by norm_num) (correction_bounds h).1
  · rw [← hr]
    exact lt_trans (correction_bounds h).2 (by norm_num)

public theorem correction_pi {p q : ℤ} (hq : 0 < q)
    (h : Fits (volume.real attracting)) (hr : -(∑' U, Affine.correction U) = π*((p:ℝ)/q)) :
    45921 ≤ q := by
  apply farey (a:=15) (b:=43051) (c:=1) (d:=2870) (p:=p)
    (by decide) (by decide) hq (by decide)
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [← hr]
    push_cast
    linarith [Real.pi_lt_d20,(correction_bounds h).1]
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [← hr]
    push_cast
    linarith [Real.pi_gt_d20,(correction_bounds h).2]

end Candidate

end
end MandelbrotArea.Periods.RadialSum
