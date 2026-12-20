module

public import MandelbrotArea.RadialSumQuadraticPairValues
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
# Exact curvature sums and unconditional loss bounds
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

public theorem main_inheritance : HasSum (inheritedBend first)
    (3/4*((zeta 5-1)/zeta 6)) := by
  have j := angle_sum (by decide : 3 ≤ 6) 1
  simp only [mul_one,Complex.one_re] at j
  have e := ((discount_sum (by decide : 3 ≤ 6)).sub j).mul_left (3/4)
  have h : mass 6 - cosine 6 = (zeta 5-1)/zeta 6 := by
    unfold mass cosine
    have p := zeta_pos (by decide : 1 < 6)
    norm_num
    field_simp
    ring
  rw [h] at e
  refine e.congr_fun fun v ↦ ?_
  rw [inheritedBend,cardioid_pairing]
  ring

public theorem disk_inheritance : HasSum (inheritedBend disk)
    (mass 6/16) := by
  refine ((discount_sum (by decide : 3 ≤ 6)).div_const 16).congr_fun fun v ↦ ?_
  rw [inheritedBend,disk_pairing]
  ring

public theorem main_loss :
    (∑' v, loss first v) ≤ 3/4*((zeta 5-1)/zeta 6) := by
  rw [← main_inheritance.tsum_eq]
  refine (loss_summable first).tsum_le_tsum (fun v ↦ (loss_upper first v).trans_eq
    (abs_of_nonneg ?_)) main_inheritance.summable
  rw [inheritedBend,cardioid_pairing]
  have q : v.val.re ≤ 1 := (Complex.re_le_norm _).trans_eq (unit_norm v)
  unfold discount
  have r := sub_nonneg.mpr q
  positivity

public theorem disk_loss : (∑' v, loss disk v) ≤ mass 6/16 := by
  rw [← disk_inheritance.tsum_eq]
  refine (loss_summable disk).tsum_le_tsum (fun v ↦ (loss_upper disk v).trans_eq
    (abs_of_nonneg ?_)) disk_inheritance.summable
  rw [inheritedBend,disk_pairing]
  unfold discount
  positivity

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
