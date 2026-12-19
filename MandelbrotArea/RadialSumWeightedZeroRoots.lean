module

public import MandelbrotArea.RadialSumWeightedZeroRecurrence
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
# At most two distinct zeros in the closed unit disk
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

/-- Holomorphic correction on the open unit disk, with an absolutely convergent
series on its boundary. -/
@[expose] public def F (z : ℂ) : ℂ := ∑' k, (C k : ℂ)*z^k

@[expose] public def root (z : ℂ) := ‖z‖ ≤ 1 ∧ F z = 0

public theorem power_bound (d : ‖z‖ ≤ 1) (k : ℕ) : ‖z^k‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) d

public theorem series (h : ‖z‖ ≤ 1) :
    HasSum (fun k ↦ (C k : ℂ)*z^k) (F z) := by
  refine (Summable.of_norm_bounded corrections.summable.abs fun k ↦ ?_).hasSum
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (power_bound h k)

public theorem root.solution (h : root z) : Solution (fun m ↦ z^m) := by
  refine ⟨⟨1,power_bound h.1⟩,fun m ↦ ?_⟩
  have a := (series h.1).mul_right (z^m)
  rw [h.2,zero_mul] at a
  refine a.congr_fun fun k ↦ ?_
  rw [Nat.add_comm,pow_add,mul_assoc]

public theorem at_most_two (v : volume.real attracting ≤ 1.50714139)
    (g : root a) (h : root b) (d : a ≠ b) (e : root c) : c = a ∨ c = b := by
  have S := ((e.solution.sub g.solution).scale (b-a)).sub
    ((h.solution.sub g.solution).scale (c-a))
  have k := S.unique v (by simp) (by simp; ring) 2
  have j : (b-a)*(c-a)*(c-b) = 0 := by linear_combination k
  rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero] at j
  exact j.imp_left fun u ↦ u.resolve_left d.symm

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
