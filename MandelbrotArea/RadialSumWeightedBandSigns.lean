module

public import MandelbrotArea.RadialSumWeightedBandRows
public import MandelbrotArea.RadialSumWeightedModels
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
# Signs of the first two corrections together and of the higher dyadic sums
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
namespace Band
open Candidate.Parity

public theorem Estimates.low (h : Estimates) :
    0.00000846140090 < pieces 0 0 + pieces 1 0 := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1-oddWeight-(1+oddWeight)/16 := by linarith [odd_weight_bounds.2]
  have d := mul_lt_mul_of_pos_left h.odd b
  have f := mul_lt_mul_of_pos_left h.twice a
  have p : 0 < oddBase := by linarith [odd_base_bounds.1]
  have m := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le p.le (by norm_num)
  have v : π/(30*Affine.fourth) < 0.0967546032995995 := by
    have := Affine.positive
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Real.pi_lt_d20,Candidate.fourth_bounds.1]
  rw [coefficient 0,ite_eq_left rfl,input,odd_areas,pieces_zero le_rfl zero_le_one,start,oddSum]
  linarith only [d,f,m,v,odd_pi_bounds.2,Real.pi_lt_d20,odd_weight_bounds.2]

public theorem Estimates.one (h : Estimates) (v : volume.real attracting ≤ 1.5065918956) :
    pieces 1 0 < -0.00001602963815 := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
  have d := mul_lt_mul_of_pos_left (show masses 1 0 < 0.211655198733535 by
    linarith only [account,h.odd,h.fourth,h.eight,Real.pi_gt_d20,v]) a
  have e := mul_lt_mul_of_pos_left h.odd b
  have j : 0.096754603299598 < π/(30*Affine.fourth) := by
    have := Affine.positive
    rw [lt_div_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d20,Candidate.fourth_bounds.2]
  rw [coefficient 0,ite_eq_left rfl,input,odd_areas]
  linarith only [d,e,j,odd_pi_bounds.1,Real.pi_gt_d20,odd_weight_bounds.1]

public theorem Estimates.two (h : Estimates) (v : volume.real attracting ≤ 1.5065918956) :
    pieces 2 0 < -0.00110444288953 := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
  have d := mul_lt_mul_of_pos_left (show masses 2 0 < 0.026979005226751 by
    linarith only [account,h.odd,h.twice,h.eight,Real.pi_gt_d20,v]) a
  have e := mul_lt_mul_of_pos_left h.odd b
  have f := mul_lt_mul_of_pos_left h.twice b
  rw [coefficient 1,ite_eq_right (by decide),input,input,odd_areas]
  linarith only [d,e,f,odd_pi_bounds.1,Real.pi_gt_d20,odd_weight_bounds.1]

public theorem Estimates.three (h : Estimates) (v : volume.real attracting ≤ 1.5065918956) :
    0.00000137429675 < pieces 3 1 := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
  have e : masses 2 1 + input 2 < 0.085859202528032 := by
    rw [input,input,input,odd_areas]
    linarith only [account,h.odd,h.twice,Real.pi_gt_d20,v,
      areas_step zero_le_one (le_refl 1) 2]
  have u := mul_lt_mul_of_pos_left e b
  have z := mul_lt_mul_of_pos_left h.eight a
  have w := inflow 2 (right_mem_Icc.mpr zero_le_one)
  simp only [feed,rate,ite_eq_right (by decide : (2:ℕ) ≠ 0)] at w
  linarith only [w,u,z,odd_weight_bounds.2]

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
