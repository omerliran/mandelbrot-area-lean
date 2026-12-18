module

public import MandelbrotArea.RadialSumDiskBounds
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
# The geometric expansion on the full moving annulus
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

public lemma chart_bound (t : q.Prime) (e : U ∈ Collar.block p) (h : ‖w‖ = 1) :
    ‖extended U (Deform.radius q ^ p * w)‖⁻¹ ≤ 4 * ‖Deform.radius q‖⁻¹ := by
  have a := Collar.mem_block.mp e
  have l : ‖Deform.radius q ^ p * w‖ < 1 := by
    rw [norm_mul,h,mul_one,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Inner.radius_strict t)
      (by rw [←a];exact (period_pos _).ne' : p ≠ 0)
  by_cases d : p=1
  · have g := norm_sub_norm_le (2:ℂ) (Deform.radius q ^ p * w)
    rw [Complex.norm_ofNat] at g
    have b : ‖2-Deform.radius q^p*w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [main_value (a.trans d) l.le,norm_div,norm_mul,Complex.norm_ofNat,inv_div,
      div_eq_mul_inv,mul_inv,norm_mul,h,mul_one,d,pow_one]
    rw [d,pow_one] at b
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) b) (by norm_num)
  have y : 1 < period U := by have := period_pos U;omega
  have b := (Cubic.reciprocal_schur y).bound _ (mem_ball_zero_iff.mpr l)
  rw [Cubic.reciprocal,norm_inv,norm_mul,Complex.norm_ofNat,mul_inv,
    inv_mul_le_iff₀ (by norm_num),mul_one] at b
  exact b.trans (le_mul_of_one_le_right (by norm_num)
    ((one_le_inv₀ (norm_pos_iff.mpr (radius_inside t.pos).1)).mpr (radius_inside t.pos).2))

public lemma annulus (t : q.Prime) (e : U ∈ Collar.block p) (d : V ∈ Collar.block p)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    ‖factorAt (Deform.radius q^p) v U V w‖⁻¹ ≤ rate q := by
  rw [factorAt,norm_mul,Complex.norm_conj,mul_inv,mul_left_comm v]
  have y := chart_bound t d (w:=v*w) (by rw [norm_mul,h,l,mul_one])
  refine (mul_le_mul (chart_bound t e l) y (by positivity) (by positivity)).trans_eq ?_
  rw [rate,scaleAt,argument_norm _ norm_one,←inv_pow]
  ring

public lemma point_series (t : q.Prime) (e : ‖b‖*rate q < 1) (p : ℕ)
    (h : ‖v‖ = 1) (l : ‖w‖ = 1) :
    HasSum (fun m ↦ b^m * Inner.block q p (Inner.power m) v w) (Inner.block q p (Inner.cauchy b) v w) := by
  have y (U : ↑components) (a : U ∈ Collar.block p) (V : ↑components) (d : V ∈ Collar.block p) :
      HasSum (fun m ↦ b^m * Deform.pairAt (Deform.radius q^p) v U V (Inner.power m) w)
        (Deform.pairAt (Deform.radius q^p) v U V (Inner.cauchy b) w) := by
    have u := (mul_le_mul_of_nonneg_left (annulus t a d h l) (norm_nonneg b)).trans_lt e
    rw [←div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr (Inner.annulus t a d h l).1)] at u
    refine ((Exterior.geometric u).mul_left (Deform.velocity (Deform.radius q^p) v U V w)).congr_fun
      fun _ ↦ ?_
    rw [Deform.pairAt,Inner.power]
    ring
  refine (hasSum_sum (fun U a ↦ hasSum_sum (y U a))).congr_fun fun m ↦ ?_
  simp only [Inner.block,slice,Product.particle,Finset.mul_sum,Deform.pairAt,Deform.velocity,factorAt]

public theorem uniform (t : q.Prime) (p : ℕ) :
    ∃ D : ℝ, ∀ (m : ℕ) (v w : ℂ), ‖v‖ = 1 → ‖w‖ = 1 →
      ‖Inner.block q p (Inner.power m) v w‖ ≤ D * rate q^(m+1) := by
  obtain ⟨D,d⟩ := Inner.velocity_bound t p
  have := rate_pos t.pos
  refine ⟨D,fun m v w h l ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d v w h l) (by positivity : 0 ≤ rate q^(m+1)))
  rw [Inner.block,slice,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun U a ↦ ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun V y ↦ ?_)
  rw [Product.particle,norm_mul,Inner.power,norm_pow,norm_inv]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (annulus t a y h l) _) (norm_nonneg _)

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
