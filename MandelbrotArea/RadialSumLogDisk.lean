module

public import MandelbrotArea.RadialSumLogResidue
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
# A bounded test with a pole at the period-one center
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

/-- A Schur multiplier on the complement of the main cardioid. -/
@[expose] public def theta (c : ℂ) := 1/2 + 3/8 * (0-c)⁻¹

public lemma disk_constraint (h : c ∉ Interior.cardioid) : ‖4*c-3‖ ≤ ‖8*c‖ := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*c) zero_lt_two
  have a : 1 ≤ ‖1-v‖ := by
    by_contra! r
    apply h
    refine ⟨1-v,mem_ball_zero_iff.mpr r,?_⟩
    rw [Interior.parameter]
    linear_combination -hv/4
  have b : 1 ≤ ‖1+v‖ := by
    by_contra! r
    apply h
    refine ⟨1+v,mem_ball_zero_iff.mpr r,?_⟩
    rw [Interior.parameter]
    linear_combination -hv/4
  have z : 0 ≤ (‖1-v‖^2-1)*(‖1+v‖^2-1) := mul_nonneg
    (by nlinarith) (by nlinarith)
  rw [show 4*c-3 = -(2+v^2) by linear_combination hv,
      show 8*c = 2-2*v^2 by linear_combination 2*hv, norm_neg]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm]
  rw [Complex.sq_norm,Complex.sq_norm] at z
  norm_num [Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im] at z ⊢
  nlinarith [sq_nonneg v.im]

public lemma not_cardioid (t : 1 < period U) (r : ‖w‖ < 1) :
    extended U w ∉ Interior.cardioid := by
  rw [← layer_one]
  exact Set.disjoint_left.mp (layer_disjoint t.ne') (period_spec U (Spectrum.inside U r))

public lemma chart_ne (t : 1 < period U) (r : ‖w‖ < 1) : extended U w ≠ 0 := by
  have a := disk_constraint (not_cardioid t r)
  intro h
  norm_num [h] at a

public theorem theta_bound (t : 1 < period U) (r : ‖w‖ < 1) :
    ‖theta (extended U w)‖ ≤ 1 := by
  have v := chart_ne t r
  rw [show theta (extended U w) = (4*extended U w-3)/(8*extended U w) by
    rw [theta,zero_sub]; field_simp; ring, norm_div,div_le_iff₀
      (norm_pos_iff.mpr (mul_ne_zero (by norm_num) v)),one_mul]
  exact disk_constraint (not_cardioid t r)

end LogMean

end
end MandelbrotArea.Periods.RadialSum
