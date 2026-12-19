module

public import MandelbrotArea.RadialSumCandidateApery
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
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Testing a rational shift of the entire affine contribution
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate

/-- A proposed finite value for the whole unweighted sum.
The equality is open. See `criterion` for the remaining identity. -/
@[expose] public def radial : ℂ :=
  -2 * (3*π/8 + π*(riemannZeta 3-1)/(2*(2*((π:ℂ)^4/90)-riemannZeta 3)) - 2/1625)

/-- The corresponding proposed area of the attracting part. -/
@[expose] public def area : ℝ := Affine.constantPart - 2/1625

public theorem zeta_three : riemannZeta 3 = (Affine.apery:ℂ) := by
  simpa [Affine.apery,Complex.ofReal_tsum] using zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)

public theorem denominator :
    (2:ℂ)*(2*((π:ℂ)^4/90) - riemannZeta 3) ≠ 0 := by
  rw [zeta_three]
  have h := Complex.ofReal_ne_zero.mpr Affine.denominator.ne'
  exact mul_ne_zero (by norm_num) (by simpa [Affine.fourth] using h)

public theorem value : radial = -2*(area:ℂ) := by
  simp [radial,area,Affine.constantPart,Affine.fourth,zeta_three]

/-- The required nonlinear sum for this candidate, prior to discounting. -/
@[expose] public def target := -2*(2*Affine.fourth-Affine.apery)/(1625*Affine.fourth)

public theorem criterion :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial ↔
      HasSum Affine.correction target := by
  rw [value,Affine.criterion]
  have e : (2*Affine.fourth-Affine.apery)/Affine.fourth *
      (area - Affine.constantPart) = target := by unfold area target; ring
  rw [e]

public theorem area_iff :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = radial ↔
      volume.real attracting = area := by
  rw [value,Affine.unweighted,← Affine.finite_part,
    mul_right_inj' (by norm_num : (-2:ℂ) ≠ 0),Complex.ofReal_inj]

public theorem fourth_bounds :
    1.08232323371113819151 < Affine.fourth ∧
      Affine.fourth < 1.08232323371113819153 := by
  have l := pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (by decide : 4 ≠ 0)
  have u := pow_lt_pow_left₀ Real.pi_lt_d20 Real.pi_pos.le (by decide : 4 ≠ 0)
  unfold Affine.fourth
  constructor <;> linarith

public theorem denominator_bounds :
    0.96258956426268209762 < 2*Affine.fourth-Affine.apery ∧
      2*Affine.fourth-Affine.apery < 0.96258956426268209767 := by
  constructor <;> linarith [fourth_bounds.1,fourth_bounds.2,apery_bounds.1,apery_bounds.2]

public theorem constant_bounds :
    1.50782265774362339949 < Affine.constantPart ∧
      Affine.constantPart < 1.50782265774362339955 := by
  have a := apery_bounds
  have d := denominator_bounds
  have p := Real.pi_gt_d20
  have q := Real.pi_lt_d20
  have t : 1 < Affine.apery := by linarith
  have v := Affine.denominator
  unfold Affine.constantPart
  constructor
  · refine lt_of_lt_of_le (b:=3*3.14159265358979323846/8 +
      3.14159265358979323846*(1.20205690315959428539-1)/(2*0.96258956426268209767))
      (by norm_num) ?_
    gcongr
    all_goals linarith
  · refine lt_of_le_of_lt (b:=3*3.14159265358979323847/8 +
      3.14159265358979323847*(1.20205690315959428540-1)/(2*0.96258956426268209762))
      ?_ (by norm_num)
    gcongr
    all_goals linarith

public theorem area_bounds :
    1.50659188851285416872 < area ∧ area < 1.50659188851285416879 := by
  unfold area
  constructor <;> linarith [constant_bounds.1,constant_bounds.2]

end Candidate

end
end MandelbrotArea.Periods.RadialSum
