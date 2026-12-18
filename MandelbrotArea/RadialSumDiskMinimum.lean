module

public import MandelbrotArea.RadialSumDiskLimit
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
# Exact minimum sampled product and the obstruction to geometric expansion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

@[expose] public def floorRadius (q : ℕ) :=
  ‖Deform.radius q‖ * (2 - ‖Deform.radius q‖) / 4

public lemma floor_pos (t : 0 < q) : 0 < floorRadius q :=
  div_pos (mul_pos (norm_pos_iff.mpr (radius_inside t).1)
    (by linarith [(radius_inside t).2])) (by norm_num)

public lemma floor_lt (t : q.Prime) : floorRadius q < 1/4 := by
  rw [floorRadius]
  nlinarith [sq_pos_of_pos (sub_pos.mpr (Inner.radius_strict t))]

public lemma chart_min (t : q.Prime) (e : U ∈ Collar.block p) (h : ‖w‖ = 1) :
    floorRadius q ≤ ‖extended U (Deform.radius q ^ p * w)‖ := by
  have a := Collar.mem_block.mp e
  have l : ‖Deform.radius q ^ p * w‖ < 1 := by
    rw [norm_mul,h,mul_one,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Inner.radius_strict t)
      (by rw [←a];exact (period_pos _).ne' : p ≠ 0)
  by_cases d : p=1
  · rw [main_value (a.trans d) l.le,norm_div,norm_mul,Complex.norm_ofNat,norm_mul,
      norm_pow,h,mul_one,d,pow_one,pow_one,floorRadius]
    have b := norm_sub_norm_le (2:ℂ) (Deform.radius q * w)
    rw [Complex.norm_ofNat,norm_mul,h,mul_one] at b
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (norm_nonneg _)) (by norm_num)
  have y : 1 < period U := by have := period_pos U;omega
  have b := (Cubic.reciprocal_schur y).bound _ (mem_ball_zero_iff.mpr l)
  have c := norm_pos_iff.mpr (Deform.point_ne U
    (((radius_inside t.pos).pow p).mul (Deform.inside h)))
  rw [Cubic.reciprocal,norm_inv,norm_mul,Complex.norm_ofNat,mul_inv,
    inv_mul_le_iff₀ (by norm_num),mul_one,inv_le_iff_one_le_mul₀ c] at b
  exact (floor_lt t).le.trans (by linarith)

public lemma product_min (t : q.Prime) (e : U ∈ Collar.block p) (d : V ∈ Collar.block p)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    floorRadius q ^ 2 ≤ ‖factorAt (Deform.radius q^p) v U V w‖ := by
  rw [factorAt,norm_mul,Complex.norm_conj,mul_left_comm v,sq]
  exact mul_le_mul (chart_min t e l)
    (chart_min t d (w:=v*w) (by rw [norm_mul,h,l,mul_one])) (floor_pos t.pos).le (norm_nonneg _)

public theorem attained (t : 0 < q) :
    factorAt (Deform.radius q) 1 Affine.first Affine.first 1 = ((floorRadius q^2:ℝ):ℂ) := by
  have h : Deform.radius q = (‖Deform.radius q‖:ℂ) := by
    rw [Deform.radius,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [factorAt,mul_one,one_mul,main_value Affine.first_period (radius_inside t).2]
  conv_lhs => rw [h]
  rw [floorRadius]
  push_cast
  simp [sq,map_ofNat]

public theorem minimum_limit : Tendsto (fun q ↦ floorRadius q ^ 2) atTop (𝓝 (1/16)) := by
  have y := ((radius_tendsto.norm.mul (radius_tendsto.norm.const_sub 2)).div_const 4).pow 2
  rw [norm_one,show ((1:ℝ)*(2-1)/4)^2=1/16 by norm_num] at y
  exact y

public theorem obstruction (t : q.Prime) (l : floorRadius q ^ 2 ≤ ‖b‖) :
    ¬ Summable (fun m ↦ b^m * Inner.power m
      (factorAt (Deform.radius q) 1 Affine.first Affine.first 1)) := by
  rw [attained t.pos]
  intro h
  let z := ((floorRadius q^2:ℝ):ℂ)
  have p : 0 < floorRadius q ^ 2 := pow_pos (floor_pos t.pos) _
  have y : z ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have a : Summable (fun m : ℕ ↦ (b/z)^m) := by
    refine (h.mul_right z).congr fun m ↦ ?_
    change b^m * (z⁻¹^(m+1)) * z = _
    rw [pow_succ,mul_assoc,mul_assoc,inv_mul_cancel₀ y,mul_one,div_pow,inv_pow,div_eq_mul_inv]
  have u := summable_geometric_iff_norm_lt_one.mp a
  rw [norm_div,div_lt_one (norm_pos_iff.mpr y),show ‖z‖ = floorRadius q ^ 2 by
    rw [show z = ((floorRadius q^2:ℝ):ℂ) by rfl,Complex.norm_real,Real.norm_of_nonneg p.le]] at u
  exact l.not_gt u

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
