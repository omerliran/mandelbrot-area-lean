module

public import MandelbrotArea.RadialSumSaddleMass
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
# An elementary exponential rate for the balanced model
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Saddle

open Susceptibility Rotation Forward Transfer Deform Compare
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma log_small : Tendsto (fun q : ℕ ↦ Real.log q / q) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

public lemma log_correction (a : ℝ) (d : ℕ) :
    Tendsto (fun q : ℕ ↦ (Real.log a + d*Real.log q) / q) atTop (𝓝 0) := by
  have y := ((tendsto_const_nhds (x:=Real.log a)).div_atTop
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop)).add
      (log_small.const_mul (d:ℝ))
  rw [mul_zero,zero_add] at y
  exact y.congr (fun _ ↦ by rw [add_div,mul_div_assoc])

public theorem log_rate (h : x ∈ Ioo 0 1) :
    Tendsto (fun q : ℕ ↦ Real.log (amount q x) / q) atTop (𝓝 (Real.log (slope x))) := by
  obtain ⟨L,b⟩ := exists_pow_lt_of_lt_one (slope_pos h) (small h)
  let a := (4/x)^4
  let c := (L:ℝ)+(1-16*location x)⁻¹
  have s := slope_pos h
  have u := h.1
  have p : 0 < a := by unfold a;positivity
  have v := sub_pos.mpr (small h)
  have g : 0 < c := by unfold c;positivity
  have m := (log_correction a 4).const_sub (Real.log (slope x))
  have n := (log_correction c 1).const_add (Real.log (slope x))
  rw [sub_zero] at m
  rw [add_zero] at n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' m n ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with q t
    have y := Real.log_le_log (by positivity) (lower h t)
    change Real.log (slope x ^ q / (a * (q:ℝ)^4)) ≤ _ at y
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul p.ne' (by positivity),
      Real.log_pow (slope x) q,Real.log_pow (q:ℝ) 4] at y
    rw [←mul_div_cancel_left₀ (Real.log (slope x)) (by positivity : (q:ℝ) ≠ 0),←sub_div]
    exact div_le_div_of_nonneg_right y (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q t
  have y := Real.log_le_log (amount_pos h t) (upper h t b.le)
  change _ ≤ Real.log (c*q*slope x^q) at y
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul g.ne' (by positivity),
    Real.log_pow,add_comm] at y
  rw [Nat.cast_one,one_mul,←mul_div_cancel_left₀ (Real.log (slope x))
    (by positivity : (q:ℝ) ≠ 0),←add_div]
  exact div_le_div_of_nonneg_right y (by positivity)

public theorem root_rate (h : x ∈ Ioo 0 1) :
    Tendsto (fun q : ℕ ↦ amount q x ^ ((q:ℝ)⁻¹)) atTop (𝓝 (slope x)) := by
  have y := Real.continuous_exp.continuousAt.tendsto.comp (log_rate h)
  rw [Real.exp_log (slope_pos h)] at y
  refine y.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q t
  rw [comp_apply,Real.rpow_def_of_pos (amount_pos h t),div_eq_mul_inv]

end TracePair.Saddle

end
end MandelbrotArea.Periods.RadialSum
