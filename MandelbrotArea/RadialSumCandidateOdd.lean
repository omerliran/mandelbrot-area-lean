module

public import MandelbrotArea.RadialSumCandidateOddWeights
public import MandelbrotArea.RadialSumCandidateForm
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
# An odd-order correction to the full affine sum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

/-- Another candidate for the nonlinear term. The geometric derivation
of the total correction with this value is open. -/
@[expose] public def oddTarget := -(π/105)*oddWeight

/-- The proposed attracting area obtained from this correction. -/
@[expose] public def oddArea := constantPart + fourth/(2*fourth-apery)*oddTarget

/-- The unweighted value this second candidate would give. -/
@[expose] public def oddRadial := -2*(oddArea:ℂ)

public theorem criterion :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddRadial ↔
      HasSum Affine.correction oddTarget := by
  have s : (2*fourth-apery)/fourth * (oddArea-constantPart) = oddTarget := by
    have t := Affine.positive
    have d := Affine.denominator
    unfold oddArea
    field_simp
    ring
  rw [oddRadial,Affine.criterion,s]

public theorem finite :
    oddArea = 3*π/8 +
      π*((apery-1)-2/1575*(14*apery-15*fourth))/(2*(2*fourth-apery)) := by
  have t := Affine.positive
  have d := Affine.denominator
  unfold oddArea oddTarget oddWeight constantPart
  field_simp
  ring

public theorem odd_weight_bounds :
    0.03658476630440490934 < oddWeight ∧ oddWeight < 0.03658476630440490937 := by
  have s := Affine.positive
  unfold oddWeight
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [apery_bounds.1,apery_bounds.2,fourth_bounds.1,fourth_bounds.2]

public theorem odd_pi_bounds :
    0.11493443305521787251 < π*oddWeight ∧ π*oddWeight < 0.11493443305521787262 := by
  have t : 0 < oddWeight := by linarith [odd_weight_bounds.1]
  constructor
  · refine lt_of_lt_of_le (b:=3.14159265358979323846*0.03658476630440490934)
      (by norm_num) ?_
    exact mul_le_mul Real.pi_gt_d20.le odd_weight_bounds.1.le (by norm_num) Real.pi_pos.le
  · refine lt_of_le_of_lt (b:=3.14159265358979323847*0.03658476630440490937)
      ?_ (by norm_num)
    exact mul_le_mul Real.pi_lt_d20.le odd_weight_bounds.2.le t.le (by norm_num)

public theorem odd_target_bounds :
    -0.0010946136481449321202 < oddTarget ∧ oddTarget < -0.0010946136481449321191 := by
  unfold oddTarget
  constructor <;> linarith [odd_pi_bounds.1,odd_pi_bounds.2]

public theorem odd_area_bounds :
    1.50659188834064110425 < oddArea ∧ oddArea < 1.50659188834064110433 := by
  have t : 0 < fourth := Affine.positive
  have d : 0 < 2*fourth-apery := Affine.denominator
  have r : 0 < -oddTarget := by linarith [odd_target_bounds.2]
  have v : oddArea = constantPart - fourth/(2*fourth-apery)*(-oddTarget) := by
    unfold oddArea
    ring
  rw [v]
  constructor
  · refine lt_of_lt_of_le (b:=1.50782265774362339949-
      1.08232323371113819153/0.96258956426268209762*0.0010946136481449321202)
      (by norm_num) ?_
    apply sub_le_sub constant_bounds.1.le
    exact mul_le_mul (div_le_div₀ (by norm_num) fourth_bounds.2.le (by norm_num)
      denominator_bounds.1.le) (by linarith [odd_target_bounds.1]) r.le (by norm_num)
  · refine lt_of_le_of_lt (b:=1.50782265774362339955-
      1.08232323371113819151/0.96258956426268209767*0.0010946136481449321191)
      ?_ (by norm_num)
    apply sub_le_sub constant_bounds.2.le
    exact mul_le_mul (div_le_div₀ t.le fourth_bounds.1.le d denominator_bounds.2.le)
      (by linarith [odd_target_bounds.2]) (by norm_num) (by positivity)

public theorem odd_fits : Fits oddArea := by
  constructor <;> linarith [odd_area_bounds.1,odd_area_bounds.2]

public theorem distinct :
    0.00000000017221306439 < Candidate.area - oddArea ∧
      Candidate.area - oddArea < 0.00000000017221306454 := by
  constructor <;> linarith [odd_area_bounds.1,odd_area_bounds.2,area_bounds.1,area_bounds.2]

public theorem incompatible : oddRadial ≠ radial := by
  rw [value,oddRadial,ne_eq,mul_right_inj' (by norm_num : (-2:ℂ) ≠ 0),Complex.ofReal_inj]
  linarith [distinct.1]

open Swarm

@[expose] public def oddForm : ClosedForm :=
  .mul (.rational (-2))
    (.add (.mul (.rational (3/8)) .pi)
      (.div (.mul .pi
        (.sub (.sub z3 (.rational 1))
          (.mul (.rational (2/1575))
            (.sub (.mul (.rational 14) z3) (.mul (.rational 15) z4))))) den))

public theorem valid : oddForm.valid := by
  have z : den.value ≠ 0 := den_value ▸ Candidate.denominator
  norm_num [oddForm,z3,z4,den,ClosedForm.valid,ClosedForm.value] at z ⊢
  exact z

public theorem form_value : oddForm.value = oddRadial := by
  norm_num [oddForm,z3,z4,ClosedForm.value,den_value,oddRadial,finite,
    zeta_three,Affine.fourth]
  ring

public theorem form_criterion :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = oddForm.value ↔
      HasSum Affine.correction oddTarget := by rw [form_value,criterion]

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
