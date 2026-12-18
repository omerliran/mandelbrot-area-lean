module

public import MandelbrotArea.RadialSumLogContraction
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
# Area domination of all integrated coefficients of the logarithmic test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

/-- The logarithmic test applied to the derivative of a chart. -/
@[expose] public def testRate (U : ↑components) (w : ℂ) :=
  theta (extended U w) * deriv (extended U) w

/-- Coefficient of order i+1 of its primitive. -/
@[expose] public def entry (U : ↑components) (i : ℕ) :=
  coeff (testRate U) i / (i+1:ℂ)

public lemma analyticChart (U : ↑components) (r : ‖w‖ < 1) :
    AnalyticAt ℂ (extended U) w :=
  (Collar.spec U).analytic w (mem_closedBall_zero_iff.mpr
    (r.le.trans (le_add_of_nonneg_right (Collar.spec U).pos.le)))

public lemma test_schur (h : 1 < period U) : Schur (fun w ↦ theta (extended U w)) := by
  constructor
  · intro w r
    have v := mem_ball_zero_iff.mp r
    have u := analyticChart U v
    exact (analyticAt_const.fun_add (analyticAt_const.fun_mul
      ((analyticAt_const.fun_sub u).fun_inv
        (sub_ne_zero.mpr (chart_ne h v).symm)))).differentiableAt.differentiableWithinAt
  exact fun _ r ↦ theta_bound h (mem_ball_zero_iff.mp r)

@[expose] public def weight (i : ℕ) := π / (i+1:ℝ)^2

public lemma weight_anti : Antitone weight := by
  intro i j e
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr e) _) _)

public lemma energy_entry (U : ↑components) (i : ℕ) :
    π * ‖entry U i‖^2 = weight i * ‖coeff (testRate U) i‖^2 := by
  rw [entry,weight,norm_div,show ‖(i+1:ℂ)‖ = (i+1:ℝ) by
    simpa using Complex.norm_natCast (i+1),div_pow]
  ring

public theorem piece_bound (h : 1 < period U) (n : ℕ) :
    ∑ i ∈ Finset.range n, π * ‖entry U i‖^2 ≤ volume.real U.val := by
  simp_rw [energy_entry]
  apply (Schur.contract weight weight_anti (fun i ↦ by unfold weight; positivity)
    (test_schur h) (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).deriv n).trans
  have e := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at e
  rw [← e.tsum_eq]
  apply le_trans _ (e.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ by
    unfold centerTerm; positivity))
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Affine.modes_term,weight,div_mul_eq_mul_div]
  change π * ‖Affine.modes U i‖^2 / (i+1:ℝ)^2 ≤ _
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) i])

public theorem entries (h : 1 < period U) :
    Summable (fun i ↦ π * ‖entry U i‖^2) ∧
      (∑' i, π * ‖entry U i‖^2) ≤ volume.real U.val :=
  ⟨summable_of_sum_range_le (fun _ ↦ by positivity) (piece_bound h),
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (piece_bound h)⟩

end LogMean

end
end MandelbrotArea.Periods.RadialSum
