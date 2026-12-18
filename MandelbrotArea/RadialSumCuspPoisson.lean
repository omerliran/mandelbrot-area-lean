module

public import MandelbrotArea.RadialSumCuspResidue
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
# Exact rational evaluation of the principal Poisson integral
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def ratio (a s c : ℝ) (z : ℂ) :=
  ((c:ℂ)-a*z)/(1-s*z)

@[expose] public def ratioCoeff (a s c : ℝ) : ℕ → ℂ
  | 0 => (c:ℂ)
  | k+1 => ((c:ℂ)*s-a)*(s:ℂ)^k

public lemma ratio_series (a c : ℝ) (h : y ∈ Ioo 0 1) (e : ‖z‖=1) :
    HasSum (fun k ↦ ratioCoeff a y c k*z^k) (ratio a y c z) := by
  rw [←hasSum_nat_add_iff' 1,Finset.sum_range_one,ratioCoeff,pow_zero,mul_one]
  have p : ‖(y:ℂ)*z‖ < 1 := by
    rw [norm_mul,e,mul_one,Complex.norm_real,Real.norm_of_nonneg h.1.le]
    exact h.2
  have v : 1-(y:ℂ)*z ≠ 0 := sub_ne_zero.mpr (by
    intro i;rw [←i,norm_one] at p;exact p.false)
  rw [show ratio a y c z - (c:ℂ) = (((c:ℂ)*y-a)*z)*(1-(y:ℂ)*z)⁻¹ by
    rw [ratio,←div_eq_mul_inv,sub_eq_iff_eq_add,div_eq_iff v,add_mul,div_mul_cancel₀ _ v];ring]
  refine ((hasSum_geometric_of_norm_lt_one p).mul_left _).congr_fun fun k ↦ ?_
  rw [ratioCoeff,mul_pow,pow_succ z]
  ring

public theorem poisson (a : ℝ) (h : y ∈ Ioo 0 1) :
    circleAverage (fun z ↦ ratio a y 1 z * conj (ratio a y 2 z)) 0 1 =
      (↑(2+(y-a)*(2*y-a)/(1-y^2):ℝ):ℂ) := by
  have e := Rotation.cross (f:=ratio a y 1) (g:=ratio a y 2)
    (A:=ratioCoeff a y 1) (B:=ratioCoeff a y 2)
    (fun _ z ↦ ratio_series a 1 h z) (fun _ z ↦ ratio_series a 2 h z)
  apply e.unique
  rw [←hasSum_nat_add_iff' 1,Finset.sum_range_one,ratioCoeff,ratioCoeff]
  have g := Complex.hasSum_ofReal.mpr
    ((hasSum_geometric_of_lt_one (sq_nonneg y)
      (pow_lt_one₀ h.1.le h.2 (by decide))).mul_left ((y-a)*(2*y-a)))
  have p : (↑(2+(y-a)*(2*y-a)/(1-y^2):ℝ):ℂ) - ↑(1:ℝ)*conj (↑(2:ℝ)) =
      (↑((y-a)*(2*y-a)*(1-y^2)⁻¹:ℝ):ℂ) := by
    rw [Complex.conj_ofReal];push_cast;ring
  rw [p]
  refine g.congr_fun fun k ↦ ?_
  rw [ratioCoeff,ratioCoeff,map_mul,map_sub,map_mul,map_pow,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.conj_ofReal]
  push_cast
  rw [pow_right_comm (y:ℂ) 2 k]
  ring

public lemma main_d (h : ‖w‖ < 1) :
    deriv (extended Affine.first) w = (1-w)/2 := by
  have e : extended Affine.first =ᶠ[𝓝 w] fun z ↦ z*(2-z)/4 := by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr h)] with z l
    exact main_value Affine.first_period (mem_ball_zero_iff.mp l).le
  rw [e.deriv_eq,(((hasDerivAt_id' w).fun_mul
    ((hasDerivAt_id' w).const_sub 2)).div_const 4).deriv]
  ring

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
