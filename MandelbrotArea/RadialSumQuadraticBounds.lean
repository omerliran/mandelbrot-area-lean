module

public import MandelbrotArea.RadialSumQuadraticFactors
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

/-!
# Comparison of total propagated energy and the two Taylor modes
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

public lemma mixed_abs (u : Pair) :
    |mixed u| ≤ ‖u.2‖*‖u.1‖ := by
  exact (Complex.abs_re_le_norm _).trans (by simp)

public lemma energy_ge (u : Pair) : 0 ≤ energy u := by
  unfold energy
  positivity

public lemma bilinear (u : Pair) :
    |2*beta*mixed u| ≤ alpha/2*‖u.1‖^2 + alpha/8*‖u.2‖^2 := by
  have a := zero_lt_one.trans_le alpha_bounds.1
  have b := beta_bounds
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonpos b.2]
  have s := mul_le_mul (by linarith only [b.1] : 2 * -beta ≤ alpha/2) (mixed_abs u)
    (abs_nonneg _) (by positivity)
  linarith only [s,mul_nonneg a.le (sq_nonneg (2*‖u.1‖-‖u.2‖))]

public lemma value_ge (u : Pair) : 0 ≤ value u := by
  have a := alpha_bounds
  unfold value
  linarith only [(abs_le.mp (bilinear u)).1, sq_nonneg ‖u.1‖,sq_nonneg ‖u.2‖,
    mul_le_mul_of_nonneg_right a.1 (sq_nonneg ‖u.1‖),
    mul_le_mul_of_nonneg_right a.2 (sq_nonneg ‖u.2‖),
    mul_le_mul_of_nonneg_right gamma_floor (sq_nonneg ‖u.2‖)]

public theorem energy_le (u : Pair) : energy u ≤ value u :=
  sub_nonneg.mp ((value_sum u).nonneg (fun _ ↦ value_ge _))

@[expose] public def bound : ℝ := 5+2*gamma

public lemma bound_one : 1 < bound := by
  unfold bound
  linarith only [gamma_floor]

public theorem value_le (u : Pair) : value u ≤ bound*energy u := by
  unfold value bound energy
  linarith only [(abs_le.mp (bilinear u)).2,sq_nonneg ‖u.1‖,sq_nonneg ‖u.2‖,
    mul_le_mul_of_nonneg_right alpha_bounds.2 (sq_nonneg ‖u.1‖),
    mul_le_mul_of_nonneg_right alpha_bounds.2 (sq_nonneg ‖u.2‖),
    mul_le_mul_of_nonneg_right gamma_floor (sq_nonneg ‖u.1‖)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
