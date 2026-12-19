module

public import MandelbrotArea.RadialSumCandidate
public import MandelbrotArea.RadialSumCandidateFarey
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
# Separating small rational candidates for the whole nonlinear correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate

public theorem fits : Fits area := by
  constructor <;> linarith [area_bounds.1,area_bounds.2]

public theorem offset :
    0.00000000168714583121 < 1.5065918902 - area ∧
      1.5065918902 - area < 0.00000000168714583128 := by
  constructor <;> linarith [area_bounds.1,area_bounds.2]

/-- Within the numerical test window a rational shift from the exact
affine sum is forced to be `2 / 1625` up to denominator 86,937.
The premise `Fits x` is essential. -/
public theorem unique_shift {p q : ℤ} (hq : 0 < q) (small : q < 86938)
    (h : Fits x) (hr : Affine.constantPart - x = (p:ℝ)/q) : x = area := by
  have l : (105:ℝ)/85313 < Affine.constantPart - x := by
    linarith [h.2,constant_bounds.1]
  have u : Affine.constantPart - x < (203:ℝ)/164937 := by
    linarith [h.1,constant_bounds.2]
  rw [hr] at l u
  rcases lt_trichotomy ((p:ℝ)/q) (2/1625) with lo|eq|hi
  · have f := farey (a:=105) (b:=85313) (c:=2) (d:=1625) (p:=p) (by decide) (by decide)
      hq (by decide) (by simpa using l) (by simpa using lo)
    omega
  · unfold area
    linarith
  · have f := farey (a:=2) (b:=1625) (c:=203) (d:=164937) (p:=p) (by decide) (by decide)
      hq (by decide) (by simpa using hi) (by simpa using u)
    omega

/-- The threshold in `unique_shift` cannot be increased by one. -/
public theorem sharp : Fits (Affine.constantPart - 107/86938) ∧
    Affine.constantPart - 107/86938 ≠ area := by
  unfold Fits area
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [constant_bounds.1,constant_bounds.2]

/-- A rational *multiple of π* as a shift would require a larger denominator. -/
public theorem pi_shift {p q : ℤ} (hq : 0 < q) (h : Fits x)
    (hr : Affine.constantPart - x = π*((p:ℝ)/q)) : 22973 ≤ q := by
  apply farey (a:=7) (b:=17868) (c:=2) (d:=5105) (p:=p) (by decide) (by decide)
    hq (by decide)
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [← hr]
    push_cast
    linarith [Real.pi_lt_d20,constant_bounds.1,h.2]
  · refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [← hr]
    push_cast
    linarith [Real.pi_gt_d20,constant_bounds.2,h.1]

/-- If the area passes the empirical test, deciding whether a small rational
shift exists would suffice for the proposed equality. -/
public theorem shift_iff (h : Fits (volume.real attracting)) :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial ↔
      ∃ p q : ℤ, 0 < q ∧ q < 86938 ∧
        Affine.constantPart - volume.real attracting = (p:ℝ)/q := by
  rw [area_iff]
  constructor
  · intro e
    exact ⟨2,1625,by decide,by decide,by rw [e,area]; push_cast; ring⟩
  · rintro ⟨p,q,hq,small,hr⟩
    exact unique_shift hq small h hr

end Candidate

end
end MandelbrotArea.Periods.RadialSum
