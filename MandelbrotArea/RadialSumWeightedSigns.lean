module

public import MandelbrotArea.RadialSumWeightedDecompose
public import MandelbrotArea.RadialSumWeightedSelected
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
# Necessary dyadic signs below explicit area thresholds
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
open Candidate.Parity

public theorem remainder :
    masses 2 0 < volume.real attracting - 1.47880626963933 := by
  have a := areas_step zero_le_one (le_refl 1) 0
  have b := areas_step zero_le_one (le_refl 1) 1
  have d := areas_step zero_le_one (le_refl 1) 2
  rw [total,odd_areas] at a
  linarith only [a,b,d,twice_area,eight_area,odd_certified,Real.pi_gt_d20]

public theorem second_upper :
    pieces 2 0 < (1-oddWeight)*(volume.real attracting-1.50690659341465) := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
  have d := mul_lt_mul_of_pos_left remainder a
  have e := mul_lt_mul_of_pos_left odd_certified b
  have f := mul_lt_mul_of_pos_left twice_area b
  have g := mul_lt_mul_of_pos_left Real.pi_gt_d20 b
  rw [coefficient 1,ite_eq_right (by decide),input,input,odd_areas]
  linarith only [d,e,f,g,odd_weight_bounds.1]

public theorem second (h : volume.real attracting ≤ 1.5065918956) :
    pieces 2 0 < -0.00030318466865 := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1+oddWeight := by linarith [odd_weight_bounds.1]
  have d := mul_lt_mul_of_pos_left (show masses 2 0 < 0.02778562596067 by
    linarith only [h,remainder]) a
  have e := mul_lt_mul_of_pos_left odd_certified b
  have f := mul_lt_mul_of_pos_left twice_area b
  have g := mul_lt_mul_of_pos_left Real.pi_gt_d20 b
  rw [coefficient 1,ite_eq_right (by decide),input,input,odd_areas]
  linarith only [d,e,f,g,odd_weight_bounds.1]

public theorem first_two : -0.00051409465016 < pieces 0 0 + pieces 1 0 := by
  have a : 0 < 1-oddWeight := by linarith [odd_weight_bounds.2]
  have b : 0 < 1-oddWeight-(1+oddWeight)/16 := by linarith [odd_weight_bounds.2]
  have d := mul_lt_mul_of_pos_left odd_certified b
  have f := mul_lt_mul_of_pos_left twice_area a
  have p : 0 < oddBase := by linarith [odd_base_bounds.1]
  have m := mul_le_mul Real.pi_lt_d20.le odd_base_bounds.2.le p.le (by norm_num)
  have v : π/(30*fourth) < 0.0967546032995995 := by
    have := Affine.positive
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Real.pi_lt_d20,Candidate.fourth_bounds.1]
  rw [coefficient 0,ite_eq_left rfl,input,odd_areas,pieces_zero le_rfl zero_le_one,start,oddSum]
  linarith only [d,f,m,v,odd_pi_bounds.2,Real.pi_lt_d20,odd_weight_bounds.2]

public theorem exact_band :
    (∑' n : ℕ, if 4 ∣ n ∧ ¬ 8 ∣ n then Affine.balance n else 0) = pieces 2 0 := by
  unfold pieces tail
  apply tsum_congr
  intro n
  have a := padicValNat_dvd_iff (p:=2) 2 n
  have b := padicValNat_dvd_iff (p:=2) 3 n
  norm_num at a b
  rw [factor_zero,ite_mul,one_mul,zero_mul]
  congr 1
  have : padicValNat 2 0 = 0 := by simp
  rcases n.eq_zero_or_pos with rfl|h
  · simp
  exact propext (by omega)

public theorem all_four :
    (∑' n : ℕ, if 4 ∣ n then Affine.balance n else 0) = pieces 2 1 := by
  unfold pieces tail
  apply tsum_congr
  intro n
  rcases n.eq_zero_or_pos with rfl|h
  · simp [balance_zero]
  have a := padicValNat_dvd_iff_le (p:=2) (n:=2) h.ne'
  norm_num at a
  simp only [factor,one_pow,ite_mul,one_mul,zero_mul,a]

public theorem all_four_upper (h : Candidate.Fits (volume.real attracting)) :
    pieces 2 1 < -0.00058051253984 := by
  have e := pieces_step zero_le_one (le_refl 1) 0
  have f := pieces_step zero_le_one (le_refl 1) 1
  rw [pieces_zero zero_le_one le_rfl,finish] at e
  linarith only [e,f,first_two,(Candidate.correction_bounds h).1]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
