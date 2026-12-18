module

public import MandelbrotArea.RadialSumPrimeBalance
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
/-!
# The cubic obeyed by the three center slopes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open Three Reversion

public lemma center_equation (a : Label) :
    11776*a.u^3 + 104*a.u = 1 := by
  have e : 23*(2*a.val+1)^3 + 13*(2*a.val+1)*a.p^2 - a.p^3 = 0 := by
    unfold Label.p
    linear_combination (-27*a.val^3+180*a.val^2+237*a.val+113)*(mem_roots.mp a.property)
  have h := a.p_ne
  unfold Label.u Label.s
  field_simp
  linear_combination 512*e

public lemma center_real_bound (a : Label) (h : a.u.im = 0) :
    ‖a.u‖ ≤ 1/104 := by
  have t : (a.u.re:ℂ) = a.u := Complex.ext rfl (by simp [h])
  have e := center_equation a
  rw [← t] at e ⊢
  have b : 11776 * a.u.re^3 + 104 * a.u.re = 1 := by exact_mod_cast e
  have q : 0 ≤ a.u.re := by
    by_contra! r
    linarith [mul_nonpos_of_nonpos_of_nonneg r.le (sq_nonneg a.u.re)]
  rw [Complex.norm_real,Real.norm_of_nonneg q]
  linarith [show 0 ≤ a.u.re^3 by positivity]

public lemma center_bound (a : Label) : ‖a.u‖ ≤ 189/2000 := by
  by_cases h : a.u.im = 0
  · exact (center_real_bound a h).trans (by norm_num)
  have x := congrArg Complex.re (center_equation a)
  have y := congrArg Complex.im (center_equation a)
  norm_num [pow_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] at x y
  have p : 11776*a.u.im^2 = 35328*a.u.re^2 + 104 := by
    apply mul_right_cancel₀ h
    linear_combination -y
  have e : a.u.re * (94208*a.u.re^2 + 208) = -1 := by
    linear_combination -x - 3*a.u.re*p
  have b := congrArg (fun z : ℝ ↦ z^2) e
  change (a.u.re * (94208*a.u.re^2 + 208))^2 = (-1:ℝ)^2 at b
  rw [mul_pow] at b
  have t : 208^2 * a.u.re^2 ≤ 1 := by
    have j := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 208)
        (show 208 ≤ 94208*a.u.re^2+208 by linarith [sq_nonneg a.u.re]) 2) (sq_nonneg a.u.re)
    linarith
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith

public lemma real_label : ∃ a : Label, ‖a.u‖ ≤ 1/104 := by
  let P : ℝ → ℝ := fun x ↦ x^3+2*x^2+3*x+1
  have h : Continuous P := by unfold P; fun_prop
  obtain ⟨r,_,e⟩ := intermediate_value_Icc (a := -1) (b := 0) (by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Icc (P (-1)) (P 0) by norm_num [P])
  let a : Label := ⟨r,mem_roots.mpr (by exact_mod_cast (show r^3+2*r^2+3*r+1 = 0 from e))⟩
  refine ⟨a,center_real_bound a ?_⟩
  have t : a.u = ((-(2*r+1)/(-8*(3*r^2+4*r+3)) : ℝ) : ℂ) := by
    simp [a,Label.u,Label.s,Label.p]
  rw [t,Complex.ofReal_im]

end Affine

end
end MandelbrotArea.Periods.RadialSum
