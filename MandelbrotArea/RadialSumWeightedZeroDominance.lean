module

public import MandelbrotArea.RadialSumWeightedZeroOverlap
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
# The quadratic term dominates all the other coefficients together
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
open Candidate.Parity

public theorem layer0 : 0.0834555599490 < masses 0 0 := by
  rw [odd_areas]; linarith only [Band.verified.odd]

public theorem layer1 : 0.2114600842938 < masses 1 0 := by
  linarith only [Band.verified.twice]

public theorem layer2 : 0.0267838907870 < masses 2 0 := by
  linarith only [Band.verified.fourth]

public theorem p_floor (a : x < masses k 0) (b : 0 ≤ x) :
    (1-0.036584766304405)*x ≤ P k := by
  exact mul_le_mul (by linarith only [odd_weight_bounds.2]) a.le b
    (by linarith only [odd_weight_bounds.2])

public theorem n_floor (a : x < masses k 0) (b : y ≤ input k) (d : 0 ≤ x+y) :
    (1+0.0365847663044049)/16*(x+y) + (if k = 0 then 0.096754603299598 else 0)
      ≤ N (k+1) := by
  rw [next]
  apply add_le_add
  · exact mul_le_mul (by linarith only [odd_weight_bounds.1]) (add_le_add a.le b) d
      (by linarith only [odd_weight_bounds.1])
  split
  · have := Affine.positive
    rw [le_div_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d20,Candidate.fourth_bounds.2]
  exact le_rfl

public theorem common_mass : 0.3173090967 ≤ ∑ k ∈ Finset.range 9, overlap k := by
  have h0 : 1.5707963267948 ≤ input 0 := by rw [input]; linarith only [Real.pi_gt_d20]
  have h1 : 0.206781485842975 ≤ input 1 := by
    rw [input]; linarith only [layer0,h0]
  have h2 : 0.052280196267096 ≤ input 2 := by
    rw [input]; linarith only [layer1,h1]
  have h3 : 0.009883010881762 ≤ input 3 := by
    rw [input]; linarith only [layer2,h2]
  have h4 : 0.001894461765207 ≤ input 4 := by
    rw [input]; linarith only [layer3,h3]
  have h5 : 0.000370459811250 ≤ input 5 := by
    rw [input]; linarith only [layer4,h4]
  have h6 : 0.000072582664868 ≤ input 6 := by
    rw [input]; linarith only [layer5,h5]
  have h7 : 0.000014071814658 ≤ input 7 := by
    rw [input]; linarith only [layer6,h6]
  have n0 : 0.0801898905 ≤ N 0 := by
    rw [first]
    have h := mul_le_mul Real.pi_gt_d20.le odd_base_bounds.1.le (by norm_num) Real.pi_pos.le
    linarith only [h]
  have m0 : 0.0801898905 ≤ overlap 0 := by
    refine common ?_ ?_
    · linarith only [p_floor layer0 (by norm_num)]
    exact n0
  have m1 : 0.2037238665 ≤ overlap 1 := by
    refine common ?_ ?_
    · linarith only [p_floor layer1 (by norm_num)]
    have h := n_floor layer0 h0 (by norm_num)
    norm_num at h
    linarith only [h]
  have m2 : 0.0270964275 ≤ overlap 2 := by
    rw [middle]
    have h := n_floor layer1 h1 (by norm_num)
    norm_num at h
    linarith only [h]
  have m3 : 0.0050797833 ≤ overlap 3 := by
    refine common ?_ ?_
    · linarith only [p_floor layer3 (by norm_num)]
    have h := n_floor layer2 h2 (by norm_num)
    norm_num at h
    linarith only [h]
  have m4 : 0.0009818851 ≤ overlap 4 := by
    refine common ?_ ?_
    · linarith only [p_floor layer4 (by norm_num)]
    have h := n_floor layer3 h3 (by norm_num)
    norm_num at h
    linarith only [h]
  have m5 : 0.0001920064 ≤ overlap 5 := by
    refine common ?_ ?_
    · linarith only [p_floor layer5 (by norm_num)]
    have h := n_floor layer4 h4 (by norm_num)
    norm_num at h
    linarith only [h]
  have m6 : 0.0000376190 ≤ overlap 6 := by
    refine common ?_ ?_
    · linarith only [p_floor layer6 (by norm_num)]
    have h := n_floor layer5 h5 (by norm_num)
    norm_num at h
    linarith only [h]
  have m7 : 0.0000064680 ≤ overlap 7 := by
    refine common ?_ ?_
    · linarith only [p_floor layer7 (by norm_num)]
    have h := n_floor layer6 h6 (by norm_num)
    norm_num at h
    linarith only [h]
  have m8 : 0.0000011504 ≤ overlap 8 := by
    refine common ?_ ?_
    · linarith only [p_floor layer8 (by norm_num)]
    have h := n_floor layer7 h7 (by norm_num)
    norm_num at h
    linarith only [h]
  norm_num [Finset.sum_range_succ]
  linarith only [m0,m1,m2,m3,m4,m5,m6,m7,m8]

public theorem dominant (h : volume.real attracting ≤ 1.50714139) :
    (∑' k, |away k|) < -C 2 :=
  sufficient h common_mass

public theorem first_pos : 0 < C 0 := by
  rw [decompose,first]
  have p : 0 < oddBase := by linarith [odd_base_bounds.1]
  have h := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le p.le (by norm_num)
  linarith only [h,p_floor layer0 (by norm_num)]

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
