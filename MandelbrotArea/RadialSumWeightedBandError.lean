module

public import MandelbrotArea.RadialSumWeightedBandSigns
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
# Extremal allocation of all omitted area
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Band
open Candidate.Parity

/-- The fourth band correction evaluated at a partial area vector.
The entries represent odd periods above one, twice an odd period
and four times an odd period, respectively. -/
@[expose] public def partialFour (x y z : ℝ) :=
  (1-oddWeight)*z - (1+oddWeight)/16*(y+x/8+π/16)

public theorem exact_four :
    pieces 2 0 = partialFour oddPart (masses 1 0) (masses 2 0) := by
  rw [coefficient 1,ite_eq_right (by decide),input,input,odd_areas,partialFour]
  ring

/-- If the omitted area is at most R, the worst possible negative
error assigns it all to periods twice an odd integer. The worst
positive error assigns it to periods four times an odd integer. -/
public theorem four_error {x y z q R : ℝ}
    (a : x ≤ oddPart) (b : y ≤ masses 1 0)
    (c : z ≤ masses 2 0) (d : q ≤ masses 3 1)
    (h : volume.real attracting ≤ 3*π/8+x+y+z+q+R) :
    partialFour x (y+R) z ≤ pieces 2 0 ∧ pieces 2 0 ≤ partialFour x y (z+R) := by
  have s : 0 < 1-oddWeight := by linarith only [odd_weight_bounds.2]
  have t : 0 < (1+oddWeight)/16 := by linarith only [odd_weight_bounds.1]
  have A : oddPart/8 + masses 1 0 ≤ x/8+(y+R) :=
    by linarith only [account,h,c,d,a]
  have B : masses 2 0 ≤ z+R := by linarith only [account,h,a,b,d]
  have C : y+x/8 ≤ masses 1 0+oddPart/8 := by linarith only [a,b]
  rw [exact_four]
  unfold partialFour
  constructor
  · exact sub_le_sub (mul_le_mul_of_nonneg_left c s.le)
      (mul_le_mul_of_nonneg_left (by linarith only [A]) t.le)
  · exact sub_le_sub (mul_le_mul_of_nonneg_left B s.le)
      (mul_le_mul_of_nonneg_left (by linarith only [C]) t.le)

/-- Eliminate the unknown total instead. A lower bound on the
correction and four partial areas give a lower bound on the full area. -/
public theorem floor_from_four {x y z q : ℝ} (a : x ≤ oddPart) (b : y ≤ masses 1 0)
    (c : z ≤ masses 2 0) (d : q ≤ masses 3 1) :
    3*π/8+x+y+z+q + (pieces 2 0-partialFour x y z)/(1-oddWeight) ≤
      volume.real attracting := by
  let T := 3*π/8+x+y+z+q
  have p : 0 < 1-oddWeight := by linarith only [odd_weight_bounds.2]
  have w := (four_error (R:=volume.real attracting-T) a b c d (by unfold T; linarith)).2
  rw [← le_sub_iff_add_le',div_le_iff₀ p]
  unfold partialFour at *
  unfold T at w
  linarith only [w]

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
