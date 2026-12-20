module

public import MandelbrotArea.RadialSumQuadraticTurnGap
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

/-!
# Separation throughout a logarithmic disk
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

@[expose] public def window (n : ℕ) (v : Turn) : ℝ :=
  1/(2*(n:ℝ)*(orderOf v.val:ℝ)^3)

public lemma window_size (p : 0 < n) (v : Turn) :
    window n v ≤ 1/(4*(orderOf v.val:ℝ)) := by
  have a := turn_order_ge_two v
  have k : (1:ℝ) ≤ n := by exact_mod_cast p
  have b := turn_order_pos v
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 2*1*((orderOf v.val:ℝ)^2*(orderOf v.val:ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (orderOf v.val:ℝ)^2 by
        nlinarith only [a]) b.le]
    _ ≤ _ := by rw [← pow_succ]; gcongr

public lemma window_one (p : 0 < n) (v : Turn) : window n v ≤ 1 := by
  have a := turn_order_ge_two v
  exact (window_size p v).trans ((div_le_one (by linarith)).mpr (by linarith))

public theorem window_gap (p : 0 < n) (e : ‖z‖ < window n v) :
    1 < 2*(orderOf v.val:ℝ)*‖v.val*Complex.exp z-1‖ := by
  have a := turn_order_pos v
  have t := (lt_div_iff₀ (by positivity)).mp (e.trans_le (window_size p v))
  have u := dist_triangle (v.val) (v.val*Complex.exp z) 1
  simp only [dist_eq_norm] at u
  rw [norm_sub_rev v.val (v.val*Complex.exp z),← mul_sub_one,norm_mul,unit_norm,one_mul] at u
  have d := Complex.norm_exp_sub_one_le (e.le.trans (window_one p v))
  linarith only [turn_gap v,t,mul_le_mul_of_nonneg_left (u.trans
    (add_le_add_left d _)) a.le]

public theorem window_log (p : 0 < n) (e : ‖z‖ < window n v)
    (k : Complex.exp w = v.val*Complex.exp z) :
    1 < 4*(orderOf v.val:ℝ)*‖w‖ := by
  have a := turn_order_pos v
  rcases le_or_gt ‖w‖ 1 with b|b
  · have y := window_gap p e
    rw [← k] at y
    linarith only [y,mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le b) a.le]
  linarith only [mul_lt_mul_of_pos_left b a,turn_order_ge_two v]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
