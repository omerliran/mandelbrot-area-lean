module

public import MandelbrotArea.RadialSumLogChart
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
# Exact evaluation of the projected coefficient on each period block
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

public lemma expanded (U : ↑components) (t : 1 < period U) (i : ℕ) :
    coeff (testRate U) i =
      1/2 * Affine.modes U i + 3/8 * coeff (logRate U) i := by
  have b := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have a : AnalyticAt ℂ (logRate U) 0 :=
    ((analyticAt_const.fun_sub b).fun_inv
      (sub_ne_zero.mpr (chart_ne t (by simp : ‖(0:ℂ)‖ < 1)).symm)).fun_mul b.deriv
  have e : testRate U = fun w ↦ 1/2 * deriv (extended U) w + 3/8 * logRate U w := by
    funext w
    rw [testRate,theta,logRate]
    ring
  rw [e,coeff_add (analyticAt_const.fun_mul b.deriv) (analyticAt_const.fun_mul a),
    Reversion.scale b.deriv,Reversion.scale a]
  rfl

public lemma modes_sum (t : 2 < p) (i : ℕ) :
    ∑ U ∈ Collar.block p, Affine.modes U i = 0 := by
  have e := TracePair.Means.sum_zero (by omega : 0 < p) (Nat.succ_pos i)
    (t.trans_le (Nat.le_mul_of_pos_right p (Nat.succ_pos i)))
  simp_rw [Affine.modes_link]
  rw [← Finset.mul_sum,← Finset.sum_coe_sort]
  exact (congrArg (fun z ↦ (i+1:ℂ)*z) e).trans (mul_zero _)

/-- Mean of the logarithmic test at total order n. -/
@[expose] public def mean (n : ℕ) : ℝ := 3*(2:ℝ)⁻¹^n / (4*n)

public theorem block_sum (t : 2 < p) (k : ℕ) (u : 0 < k) :
    ∑ U ∈ Collar.block p, entry U (k-1) = (count p:ℂ) * mean (p*k) := by
  have d : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have e := log_sum (by omega : 1 < p) u
  have z := (eq_div_iff d).mpr ((mul_comm _ _).trans e)
  unfold entry
  rw [← Finset.sum_div,
    Finset.sum_congr (s₂:=Collar.block p)
      (g:=fun U ↦ 1/2 * Affine.modes U (k-1) + 3/8 * coeff (logRate U) (k-1)) rfl
      (fun U h ↦ expanded U (by rw [Collar.mem_block.mp h]; omega) _),
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,modes_sum t,mul_zero,zero_add,
    z,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel u,mean]
  push_cast
  ring

end LogMean

end
end MandelbrotArea.Periods.RadialSum
