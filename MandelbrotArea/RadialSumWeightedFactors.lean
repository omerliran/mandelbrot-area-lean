module

public import MandelbrotArea.RadialSumWeightedFrequency
public import MandelbrotArea.RadialSumCandidateOddPositive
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
# The zeta factors for each dyadic weight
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
open Candidate.Parity

@[expose] public def scale (t : ℝ) := 15*(8-t)*fourth
@[expose] public def top (t : ℝ) := 7*(16-t)*apery
@[expose] public def gap (t : ℝ) := 2*scale t-top t
@[expose] public def change (t : ℝ) := defect (tune 2 t)
@[expose] public def outside (t : ℝ) := amount (tune 2 t)

public theorem scale_pos (b : t ≤ 1) : 0 < scale t :=
  mul_pos (mul_pos (by norm_num) (by linarith)) Affine.positive

public theorem gap_pos (b : t ≤ 1) : 0 < gap t := by
  have a : 0 < 30*fourth-7*apery := by linarith [denominator,Affine.positive]
  unfold gap scale top
  linarith only [mul_nonneg (sub_nonneg.mpr b) a.le,denominator]

public theorem factors (a : 0 ≤ t) (b : t ≤ 1) :
    cost (tune 2 t) = top t / scale t - 1 ∧
    slopeCost (tune 2 t) = (top t/scale t-(16-t)/(15*fourth))/2 := by
  have p := modified Nat.prime_two a b (by decide) third_value
  have q := modified Nat.prime_two a b (by decide) fourth_value
  norm_num at p q
  unfold cost slopeCost top scale
  rw [p,q]
  have i : 0 < 8-t := by linarith
  have j : 0 < 16-t := by linarith
  have k := Affine.positive
  constructor <;> field_simp

public theorem formula (a : 0 ≤ t) (b : t ≤ 1) :
    outside t =
      (π*(7*apery-8+t)*(16-t)/2 + scale t*change t)/gap t := by
  obtain ⟨p,q⟩ := factors a b
  rw [eq_div_iff (gap_pos b).ne',change,defect,p,q]
  have u := scale_pos b
  have h := Affine.positive
  have r : (16-t)/(15*fourth)*scale t = (16-t)*(8-t) := by
    unfold scale
    field_simp
  have s : top t/scale t*scale t = top t := div_mul_cancel₀ _ u.ne'
  unfold outside gap
  have j : top t = 7*(16-t)*apery := rfl
  linear_combination (norm:=ring) (amount (tune 2 t)+π/2)*s - (π/2)*r + (π/2)*j

public theorem radial_formula (a : 0 ≤ t) (b : t ≤ 1) :
    HasSum (fun z : {z : ℂ | ‖z‖ = 1} ↦ ((t ^ indexAt z.val : ℝ):ℂ) * scaledRadial z.val)
      (-2 * ((3*π/8+(π*(7*apery-8+t)*(16-t)/2 + scale t*change t)/gap t : ℝ):ℂ)) := by
  rw [← formula a b]
  exact dyadic a b

end Weighted

end
end MandelbrotArea.Periods.RadialSum
