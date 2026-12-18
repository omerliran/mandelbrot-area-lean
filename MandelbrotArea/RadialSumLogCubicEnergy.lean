module

public import MandelbrotArea.RadialSumLogCubicDefect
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
# A simultaneous square and cube estimate on all Taylor orders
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

namespace Cubic

public lemma entry_le (t : 1 < period U) (i : ℕ) : ‖Test.entry lens U i‖ ≤ 1 := by
  have e := Test.piece_bound lens_admissible t (i+1)
  have h : π * ‖Test.entry lens U i‖^2 ≤ volume.real M := by
    apply le_trans _ (e.trans (measureReal_mono (component_sub U) Interior.finite_M))
    exact Finset.single_le_sum (f:=fun j ↦ π * ‖Test.entry lens U j‖^2) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  have q : 0 ≤ F 1 := by
    simp only [F,Damped.series,one_pow,mul_one]
    exact tsum_nonneg weight_nn
  rw [area_endpoint] at h
  have z := le_of_mul_le_mul_left h Real.pi_pos
  nlinarith

@[expose] public def level (i : ℕ) := if i = 0 then π/3 else 4/3 * weight i

public lemma decreasing : Antitone level := by
  intro i j h
  have p : 4/3 * weight 1 = π/3 := by norm_num [weight]
  by_cases e : j = 0
  · rw [show i = j by omega]
  by_cases a : i = 0
  · rw [a,level,level,ite_eq_right e,ite_eq_left (rfl : (0:ℕ) = 0),← p]
    exact mul_le_mul_of_nonneg_left (weight_anti (by omega : 1 ≤ j)) (by norm_num)
  simp only [level,ite_eq_right a,ite_eq_right e]
  exact mul_le_mul_of_nonneg_left (weight_anti h) (by norm_num)

@[expose] public def charge (z : ℂ) := π * (‖z‖^2 + ‖z‖^3/3)

public lemma charge_pos (z : ℂ) : 0 ≤ charge z := by unfold charge; positivity

public lemma initial (t : 1 < period U) :
    charge (Test.entry lens U 0) - level 0 * ‖coeff (Test.rate lens U) 0‖^2 ≤
      centerTerm (central U) (0+1) - level 0 * ‖coeff (deriv (extended U)) 0‖^2 := by
  rw [Affine.modes_term,Affine.modes,charge,Test.entry,level,Reversion.zero,Reversion.zero,
    Test.rate,norm_mul]
  rw [show Lauricella.taylor (deriv (extended U)) 0 = _ from Reversion.zero _]
  norm_num
  have d := first_derivative t
  linear_combination π/3 * ‖deriv (extended U) 0‖^2 * d

public lemma later (t : 1 < period U) (h : 0 < i) :
    charge (Test.entry lens U i) - level i * ‖coeff (Test.rate lens U) i‖^2 ≤
      centerTerm (central U) (i+1) - level i * ‖coeff (deriv (extended U)) i‖^2 := by
  rw [level,ite_eq_right h.ne']
  have e : weight i * ‖coeff (Test.rate lens U) i‖^2 = π * ‖Test.entry lens U i‖^2 := by
    rw [Test.entry,weight,norm_div,show ‖(i+1:ℂ)‖ = (i+1:ℝ) by
      simpa using Complex.norm_natCast (i+1),div_pow]
    ring
  apply le_trans (b:=0)
  · rw [mul_assoc (4/3:ℝ),e,charge]
    linear_combination π/3 * ‖Test.entry lens U i‖^2 * entry_le t i
  apply sub_nonneg.mpr
  rw [Affine.modes_term,weight]
  change _ * ‖Affine.modes U i‖^2 ≤ _
  have a : 1 ≤ (i:ℝ) := by exact_mod_cast h
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg ‖Affine.modes U i‖)]

public theorem bound (t : 1 < period U) (n : ℕ) :
    ∑ i ∈ Finset.range n, charge (Test.entry lens U i) ≤ volume.real U.val := by
  have p := Schur.contract level decreasing
    (fun i ↦ by unfold level weight; split_ifs <;> positivity) (lens_schur t)
    (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).deriv n
  have e := (hasSum_nat_add_iff' 1).mpr (Collar.area_sum U)
  rw [Finset.sum_range_one,show centerTerm (central U) 0 = 0 by simp [centerTerm],sub_zero] at e
  rw [← e.tsum_eq]
  apply le_trans _ (e.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ by
    unfold centerTerm; positivity))
  apply (sub_le_sub_iff_right (Schur.energy level n (Test.rate lens U))).mp
  apply le_trans _ (sub_le_sub_left p _)
  rw [Schur.energy,Schur.energy,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases i with
  | zero => exact initial t
  | succ i => exact later t (Nat.succ_pos i)

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
