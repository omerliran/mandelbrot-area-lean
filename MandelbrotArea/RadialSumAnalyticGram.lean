module

public import MandelbrotArea.RadialSumGram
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
# The exact child tangents of any parent from its Taylor coefficients
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open Lauricella

public theorem absolute_grid {a : ℕ → ℂ} (h : Summable a) :
    Summable (fun p : Turn × (ℕ × ℕ) ↦ sampleCell a p.2.1 p.2.2 p.1) := by
  have b : Summable (fun t : ℕ × ℕ ↦ ‖a t.1‖*‖a t.2‖) :=
    summable_mul_of_summable_norm h.norm.norm h.norm.norm
  apply Summable.of_norm_bounded (summable_mul_of_summable_norm weights.summable.norm b.norm)
  rintro ⟨w,i,j⟩
  change ‖sampleCell a i j w‖ ≤ weight w * (‖a i‖*‖a j‖)
  rw [sampleCell,norm_mul,Real.norm_of_nonneg (weight_nonnegative w)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonnegative w)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by simp [norm_pow,unit_norm])

public lemma sample_grid {a : ℕ → ℂ} (w : Turn) (h : HasSum (fun i ↦ a i*w.val^i) z) :
    HasSum (fun p : ℕ × ℕ ↦ sampleCell a p.1 p.2 w) (weight w * ‖z‖^2) := by
  have b := Complex.hasSum_conj'.mpr h
  have e := Complex.hasSum_re (h.mul b
    (summable_mul_of_summable_norm h.summable.norm b.summable.norm))
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at e
  exact e.mul_left _

@[expose] public def quadraticForm (a : ℕ → ℂ) :=
  ∑' ij : ℕ × ℕ, cell a ij.1 ij.2

public theorem analytic_sum {a : ℕ → ℂ} (h : Summable a) (F : Turn → ℂ)
    (e : ∀ w, HasSum (fun i ↦ a i*w.val^i) (F w)) :
    HasSum (fun w : Turn ↦ weight w * ‖F w‖^2) (quadraticForm a) := by
  have b := (absolute_grid h).hasSum
  have p := ((Equiv.prodComm _ _).hasSum_iff.mpr b).prod_fiberwise
    (g:=fun t : ℕ × ℕ ↦ cell a t.1 t.2) fun t ↦ cell_sum a t.1 t.2
  have y := b.prod_fiberwise (g:=fun w ↦ weight w * ‖F w‖^2)
    fun w ↦ sample_grid w (e w)
  rw [← p.tsum_eq] at y
  exact y

@[expose] public def modes (U : ↑components) := taylor (deriv (extended U))

public lemma modes_expand (U : ↑components) (h : ‖z‖ = 1) :
    HasSum (fun i ↦ modes U i * z^i) (deriv (extended U) z) := by
  have e := Collar.spec U
  exact expand (fun w hw ↦ (e.analytic w hw).deriv) (h.trans_lt (lt_add_of_pos_right _ e.pos))

public lemma modes_summable (U : ↑components) : Summable (modes U) := by
  simpa using (modes_expand U norm_one).summable

public theorem all_children (U : ↑components) :
    HasSum (fun w : Turn ↦ linearArea (target (U,w)) 1) (π*quadraticForm (modes U)) := by
  have e := analytic_sum (modes_summable U) (fun w ↦ deriv (extended U) w.val)
    (fun w ↦ modes_expand U (unit_norm w))
  refine (e.mul_left π).congr_fun fun w ↦ ?_
  rw [transport,linearArea,mul_left_comm]

end Affine

end
end MandelbrotArea.Periods.RadialSum
