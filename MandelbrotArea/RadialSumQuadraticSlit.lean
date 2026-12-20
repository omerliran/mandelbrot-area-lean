module

public import MandelbrotArea.RadialSumQuadraticLift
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exclusion of the principal slit including angles near the cusp
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn}

/-- Exclude the entire slit, including the tip. -/
@[expose] public def slit := {c : ℂ | c.im = 0 ∧ 1/4 ≤ c.re}

public lemma patch_left (e : z ∈ patch 1 v) : z.re < 1 := by
  obtain ⟨a,l,rfl⟩ := e
  have k := mem_ball_zero_iff.mp l
  have p := turn_order_pos v
  have t := turn_order_ge_two v
  have b : 2*‖a‖ < 1/(2*(orderOf v.val:ℝ)^2) := by
    refine (mul_lt_mul_of_pos_left k two_pos).trans_le ?_
    rw [window,Nat.cast_one]
    field_simp
    linarith only [t]
  have d := Complex.norm_exp_sub_one_le (k.le.trans (window_one one_pos v))
  have h := Complex.re_le_norm (v.val*Complex.exp a-v.val)
  rw [Complex.sub_re,← mul_sub_one,norm_mul,unit_norm,one_mul] at h
  have g : 1/(orderOf v.val:ℝ)^2 ≤ ‖v.val-1‖^2 := by
    rw [div_le_iff₀ (by positivity),← mul_pow,mul_comm]
    exact one_le_pow₀ (turn_gap v)
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    unit_norm,one_pow,Complex.normSq_one,map_one,mul_one] at g
  rw [show 1/(2*(orderOf v.val:ℝ)^2) = 1/(orderOf v.val:ℝ)^2/2 by ring] at b
  linarith only [b,d,h,g]

public lemma avoid_slit (h : z.re < 1) : Interior.parameter z ∉ slit := by
  intro t
  obtain ⟨u,l⟩ := t
  have vi : (Interior.parameter z).im = (1-z.re)*z.im/2 := by
    simp [Interior.parameter,pow_two,Complex.mul_im]
    ring
  rw [vi,div_eq_zero_iff] at u
  have b := (mul_eq_zero.mp (u.resolve_right (by norm_num))).resolve_left (sub_ne_zero.mpr h.ne')
  have vr : (Interior.parameter z).re = z.re/2-z.re^2/4 := by
    simp [Interior.parameter,pow_two,Complex.mul_re,b]
  rw [vr] at l
  nlinarith only [l,sq_pos_of_pos (sub_pos.mpr h)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
