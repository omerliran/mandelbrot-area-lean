module

public import MandelbrotArea.RadialSumQuadraticRotation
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
# Exclusion of competing rotation disks up to four times the order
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

public theorem rotation_exclusion (p : 0 < n) (t : 0 < d)
    (y : d ≤ 4 * orderOf v.val) (e : w^d = 1) (b : w ≠ v.val)
    (j : w*Complex.exp a = v.val*Complex.exp z)
    (l : ‖z‖ < 1/((n:ℝ)*(orderOf v.val:ℝ)^3)) :
    2*(n:ℝ)*a.re < (d:ℝ)*‖a‖^2 := by
  have q := turn_order_pos v
  have h := turn_order_ge_two v
  have k : (1:ℝ) ≤ n := by exact_mod_cast p
  have d₀ : (d:ℝ) ≤ 4*(orderOf v.val:ℝ) := by exact_mod_cast y
  have g : ‖w‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) one_pos.le t.ne').mp
    rw [← norm_pow,e,norm_one,one_pow]
  have r : a.re = z.re := by
    apply Real.exp_injective
    have s := congrArg (fun x : ℂ ↦ ‖x‖) j
    simpa only [norm_mul,g,unit_norm,one_mul,Complex.norm_exp] using s
  have u : (orderOf v.val:ℝ)*d*‖z‖ < 2 := by
    calc
      _ < (orderOf v.val:ℝ)*d*(1/((n:ℝ)*(orderOf v.val:ℝ)^3)) :=
        mul_lt_mul_of_pos_left l (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith only [d₀,h,mul_le_mul_of_nonneg_right k
          (sq_nonneg (orderOf v.val:ℝ))]
  have v₀ : 4 < (orderOf v.val:ℝ)*d*‖a‖ := by
    have s := mul_le_mul_of_nonneg_left (norm_sub_le a z)
      (show 0 ≤ (orderOf v.val:ℝ)*d by positivity)
    linarith only [rotation_distance t e b j,u,Real.pi_gt_three,s]
  have f := pow_lt_pow_left₀ v₀ (by norm_num) (show (2:ℕ) ≠ 0 by decide)
  rw [r]
  refine (mul_lt_mul_of_pos_left ((Complex.re_le_norm z).trans_lt l)
    (by positivity : 0 < 2*(n:ℝ))).trans ?_
  field_simp
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ d by positivity)
  linarith only [d₀,mul_lt_mul_of_pos_right f q,q]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
