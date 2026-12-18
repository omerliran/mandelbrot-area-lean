module

public import MandelbrotArea.RadialSumPairConcentration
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
# Exact growth of a positive rational sequence obtained by holomorphic traces only
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

@[expose] public def diagonal (j : ℕ) := average j j

@[expose] public def growth (j : ℕ) := (diagonal j : ℝ)^((j:ℝ)⁻¹)

@[expose] public def exponent := 1 + volume.real attracting / π

public lemma exponent_pos : 0 < exponent := by unfold exponent; positivity

public lemma diagonal_one (j : ℕ) : 1 ≤ diagonal j := average_one j j

public lemma diagonal_pos (j : ℕ) : 0 < (diagonal j:ℝ) := by
  exact_mod_cast zero_lt_one.trans_le (diagonal_one j)

public theorem diagonal_le (j : ℕ) : (diagonal j : ℝ) ≤ exponent ^ j :=
  (average_bound j j).trans (pow_le_pow_left₀ (budget_pos j).le (budget_le j) _)

public theorem overtakes (a : 0 ≤ x) (h : x < exponent) :
    ∀ᶠ j : ℕ in atTop, x^j < (diagonal j:ℝ) := by
  obtain ⟨n,b⟩ := (budget_limit.eventually_const_lt h).exists
  have t := budget_pos n
  have r : ‖x / budget n‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg a t.le)]
    exact (div_lt_one t).mpr b
  have u := tendsto_pow_atTop_nhds_zero_of_norm_lt_one r
  have v := frequency_pos n
  filter_upwards [eventually_ge_atTop n,
    u.eventually_lt_const (half_pos v),
    (concentration n).eventually_const_lt (half_lt_self v)] with j hj d e
  rw [div_pow] at d
  have q : x^j < (average n j:ℝ) := (div_lt_div_iff_of_pos_right
    (pow_pos t j)).mp (d.trans e)
  exact q.trans_le (by exact_mod_cast average_mono j hj)

public theorem rate : Tendsto growth atTop (𝓝 exponent) := by
  refine tendsto_order.mpr ⟨fun r e ↦ ?_,fun r e ↦ ?_⟩
  · by_cases d : 0 ≤ r
    · filter_upwards [overtakes d e,eventually_gt_atTop 0] with j h p
      have t : 0 < (j:ℝ) := by exact_mod_cast p
      have v := Real.rpow_lt_rpow (pow_nonneg d j) h (inv_pos.mpr t)
      rwa [Real.pow_rpow_inv_natCast d p.ne'] at v
    exact Eventually.of_forall fun j ↦ (not_le.mp d).trans (Real.rpow_pos_of_pos (diagonal_pos j) _)
  · filter_upwards [eventually_gt_atTop 0] with j p
    apply lt_of_le_of_lt _ e
    rw [growth]
    have t := Real.rpow_le_rpow (diagonal_pos j).le (diagonal_le j)
      (show 0 ≤ (j:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast exponent_pos.le p.ne'] at t

public theorem radial_growth :
    Tendsto (fun j ↦ -2*(π:ℂ)*((growth j:ℂ)-1)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp rate).sub_const 1).const_mul
    (-2*(π:ℂ))
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  convert h using 1
  congr 1
  unfold exponent
  push_cast
  field_simp
  ring_nf

end TracePair

end
end MandelbrotArea.Periods.RadialSum
