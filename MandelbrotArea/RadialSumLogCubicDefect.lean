module

public import MandelbrotArea.RadialSumLogCubicPick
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
# A cubic defect from the reciprocal and quadratic tests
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

public lemma far (h : 1/3 ≤ ‖4*reciprocal c-3‖) (e : ‖reciprocal c‖ ≤ 1) :
    ‖lens c‖^2 ≤ 2*‖slope (reciprocal c)‖ := by
  let x := reciprocal c
  have z := norm_sub_le (4*x) 3
  have j := norm_sub_le (4*x-3) 3
  rw [show 4*x-3-3 = 2*(2*x-3) by ring,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat] at j
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_ofNat] at z
  have q : ‖4*x-3‖ ≤ 7 := by linarith
  have u : 9*‖2*x-3‖^2 ≤ 88*‖4*x-3‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr q),norm_nonneg (2*x-3),
      norm_nonneg (4*x-3)]
  rw [lens_eq,slope]
  norm_num only [norm_mul,norm_div,norm_neg,norm_pow,Complex.norm_ofNat]
  linear_combination 9/121 * ‖x‖^2 * u

public lemma near (h : ‖4*reciprocal c-3‖ ≤ 1/3) :
    2/3 ≤ ‖reciprocal c‖ ∧ ‖lens c‖ ≤ 41/44 := by
  have q := norm_sub_le (4*reciprocal c) (4*reciprocal c - 3)
  rw [sub_sub_cancel,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat] at q
  refine ⟨by linarith,?_⟩
  have z := norm_sub_le ((4*reciprocal c-3)^2) 9
  rw [show (4*reciprocal c-3)^2-9 = 88/9*lens c by rw [lens_eq]; ring,
    norm_pow,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat] at z
  norm_num at z
  nlinarith [norm_nonneg (4*reciprocal c-3)]

public lemma near_deriv (h : 2/3 ≤ ‖reciprocal c‖)
    (p : ‖-4*reciprocal c^2*z‖ ≤ 1-‖reciprocal c‖^2) :
    ‖z‖ ≤ 5/16 := by
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,norm_pow] at p
  have u : 4/9 ≤ ‖reciprocal c‖^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right u (norm_nonneg z)]

public lemma defect (b : ‖lens c‖ ≤ 1) (e : ‖reciprocal c‖ ≤ 1)
    (d : ‖slope (reciprocal c)*z‖ ≤ 1-‖lens c‖^2)
    (p : ‖-4*reciprocal c^2*z‖ ≤ 1-‖reciprocal c‖^2) :
    ‖lens c‖^3 * ‖z‖ ≤ 2 * (1-‖lens c‖^2) := by
  rcases le_total (1/3) ‖4*reciprocal c-3‖ with h|h
  · rw [norm_mul] at d
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (sq_nonneg _) b).trans (far h e)) (norm_nonneg z)).trans
    linarith
  obtain ⟨j,k⟩ := near h
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) k 3) (near_deriv j p)
    (norm_nonneg _) (by norm_num)).trans
  nlinarith [norm_nonneg (lens c)]

public theorem first_derivative (t : 1 < period U) :
    ‖lens (extended U 0)‖^3 * ‖deriv (extended U) 0‖ ≤
      2 * (1-‖lens (extended U 0)‖^2) := by
  have u := lens_schur t
  have v := reciprocal_schur t
  have d := (analyticChart U (by simp : ‖(0:ℂ)‖ < 1)).differentiableAt.hasDerivAt
  have e := chart_ne t (by simp : ‖(0:ℂ)‖ < 1)
  exact defect (u.bound _ (mem_ball_self one_pos)) (v.bound _ (mem_ball_self one_pos))
    (pick u (lens_deriv d e)) (pick v (reciprocal_deriv d e))

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
