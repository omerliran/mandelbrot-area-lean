module

public import MandelbrotArea.RadialSumLogVarianceLinear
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
# A derivative estimate at the center of every multiplier disk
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

public lemma pick (h : Schur f) (d : HasDerivAt f z 0) : ‖z‖ ≤ 1-‖f 0‖^2 := by
  have u := h.bound 0 (mem_ball_self one_pos)
  have v : 0 ≤ 1-‖f 0‖^2 := by nlinarith [norm_nonneg (f 0)]
  by_cases t : ‖f 0‖ < 1
  · have b := (h.next_schur t).bound 0 (mem_ball_self one_pos)
    have r := h.nonzero t (mem_ball_self one_pos)
    have j : HasDerivAt (Schur.change f) (z / (1-conj (f 0)*f 0)) 0 := by
      convert (d.sub_const (f 0)).fun_div ((d.const_mul (conj (f 0))).const_sub 1) r using 1
      · rfl
      rw [sub_self,zero_mul,sub_zero]
      field_simp
    rw [Schur.nextTest,dslope_same,j.deriv,norm_div,div_le_iff₀ (norm_pos_iff.mpr r),
      one_mul,mul_comm (conj (f 0)),Complex.mul_conj,← Complex.sq_norm,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg v] at b
    exact b
  rw [← d.deriv,(h.boundary (not_lt.mp t)).deriv_eq]
  change ‖deriv (fun _ : ℂ ↦ f 0) 0‖ ≤ _
  rw [deriv_const']
  change ‖(0 : ℂ)‖ ≤ _
  rwa [norm_zero]

@[expose] public def reciprocal (c : ℂ) := (4*c)⁻¹

public theorem reciprocal_schur (t : 1 < period U) :
    Schur (fun w ↦ reciprocal (extended U w)) := by
  constructor
  · intro w h
    have r := mem_ball_zero_iff.mp h
    exact ((analyticAt_const.fun_mul (analyticChart U r)).fun_inv
      (mul_ne_zero (by norm_num) (chart_ne t r))).differentiableAt.differentiableWithinAt
  intro w h
  have e := cardioid_constraint (not_cardioid t (mem_ball_zero_iff.mp h))
  rw [reciprocal,norm_inv]
  exact inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (1-4*extended U w), norm_nonneg (4*extended U w)])

public lemma reciprocal_deriv (d : HasDerivAt g z 0) (v : g 0 ≠ 0) :
    HasDerivAt (fun w ↦ reciprocal (g w)) (-4*reciprocal (g 0)^2*z) 0 := by
  convert (d.const_mul 4).inv (mul_ne_zero (by norm_num) v) using 1
  · rfl
  rw [reciprocal]
  ring

@[expose] public def slope (x : ℂ) := -36/11 * x^2*(4*x-3)

public lemma lens_eq (c : ℂ) :
    lens c = 9/11*reciprocal c*(2*reciprocal c-3) := by
  unfold lens doublePole pole reciprocal
  rw [zero_sub,inv_neg,mul_inv_rev]
  ring

public lemma lens_deriv (d : HasDerivAt g z 0) (v : g 0 ≠ 0) :
    HasDerivAt (fun w ↦ lens (g w)) (slope (reciprocal (g 0))*z) 0 := by
  have e := reciprocal_deriv d v
  simp_rw [lens_eq]
  convert (e.const_mul (9/11)).fun_mul ((e.const_mul 2).sub_const 3) using 1
  rw [slope]
  ring

end Cubic

end LogMean

end
end MandelbrotArea.Periods.RadialSum
