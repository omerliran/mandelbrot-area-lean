module

public import MandelbrotArea.RadialSumWeightedZeroRoots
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
# Each of two interior roots must be simple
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
namespace Zeros

@[expose] public def slope (z : ℂ) (k : ℕ) := (k : ℂ)*z^(k-1)

public theorem slope_bound (h : ‖z‖ ≤ r) (q : r < 1) (n : ℕ) :
    ‖slope z n‖ ≤ 1/(1-r) := by
  have w : 0 < 1-r := sub_pos.mpr q
  induction n with
  | zero => simp only [slope,Nat.cast_zero,zero_mul,norm_zero]; positivity
  | succ n ih =>
    have k : slope z (n+1) = z^n + z*slope z n := by
      cases n with
      | zero => simp [slope]
      | succ n => simp only [slope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring
    rw [k]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (power_bound (h.trans q.le) n)
      (mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h))).trans ?_
    exact le_of_eq (by field_simp; ring)

public theorem shifted (m : ℕ) (h : ‖z‖ < 1) :
    HasDerivAt (fun y ↦ F y * y^m) (∑' k, (C k : ℂ)*slope z (m+k)) z ∧
      Summable (fun k ↦ (C k : ℂ)*slope z (m+k)) := by
  obtain ⟨r,a,b⟩ := exists_between h
  have s := corrections.summable.abs.mul_right (1/(1-r))
  have d : ∀ k, ∀ y ∈ ball (0 : ℂ) r, ‖(C k : ℂ)*slope y (m+k)‖ ≤ |C k| * (1/(1-r)) := by
    intro k y u
    rw [mem_ball_zero_iff] at u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (slope_bound u.le b _) (abs_nonneg _)
  have l : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr a
  refine ⟨?_,s.of_norm_bounded fun k ↦ d k z l⟩
  have e : (fun y ↦ F y * y^m) = (fun y ↦ ∑' k, (C k : ℂ)*y^(m+k)) := by
    funext y
    rw [F,← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.add_comm,pow_add,mul_assoc]
  rw [e]
  refine hasDerivAt_tsum_of_isPreconnected (g:=fun k y ↦ (C k : ℂ)*y^(m+k)) s
    isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (fun k y _ ↦ ?_) d l ?_ l
  · exact (hasDerivAt_pow _ _).const_mul _
  refine ((series h.le).mul_right (z^m)).summable.congr fun k ↦ ?_
  rw [Nat.add_comm,pow_add,mul_assoc]

public theorem on_disk (h : ‖z‖ < 1) : DifferentiableAt ℂ F z := by
  simpa using (shifted 0 h).1.differentiableAt

public theorem tangent (g : root a) (e : ‖a‖ < 1) (d : deriv F a = 0) :
    Solution (slope a) := by
  refine ⟨⟨1/(1-‖a‖),slope_bound le_rfl e⟩,fun m ↦ ?_⟩
  have h := (on_disk e).hasDerivAt.mul (hasDerivAt_pow m a)
  rw [g.2,d,zero_mul,zero_mul,add_zero] at h
  exact (shifted m e).2.hasSum_iff.mpr ((shifted m e).1.unique h)

public theorem simple (v : volume.real attracting ≤ 1.50714139) (g : root a) (e : ‖a‖ < 1)
    (h : root b) (d : a ≠ b) : deriv F a ≠ 0 := by
  intro k
  have S := (h.solution.sub g.solution).sub ((tangent g e k).scale (b-a))
  have j := S.unique v (by simp [slope]) (by simp [slope]) 2
  norm_num [slope] at j
  apply pow_ne_zero 2 (sub_ne_zero.mpr d.symm)
  linear_combination j

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
