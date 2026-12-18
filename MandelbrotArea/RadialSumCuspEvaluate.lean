module

public import MandelbrotArea.RadialSumCuspNormal
public import MandelbrotArea.RadialSumCuspPoisson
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
# The principal diagonal resolvent on its positive branch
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

@[expose] public def path (q : ℕ) (y : ℝ) :=
  level q - (amp q)^3*(1-y)^2/(8*y)

public lemma path_complex (q : ℕ) (y : ℝ) :
    (path q y:ℂ) = ((amp q:ℂ)*(2-amp q)/4)^2 - (amp q:ℂ)^3*(1-y)^2/(8*y) := by
  rw [path,level,floorRadius,amp]
  push_cast
  rfl

public lemma factor (q : ℕ) (h : 0 < y) (e : ‖z‖=1) :
    ((amp q:ℂ)*z*(2-(amp q:ℂ)*z)/4) * conj ((amp q:ℂ)*z*(2-(amp q:ℂ)*z)/4)
      - (path q y:ℂ) =
      (amp q:ℂ)^3/(8*y) * ((1-(y:ℂ)*z)*(1-(y:ℂ)*conj z)) := by
  have i : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have l : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,e];norm_num
  rw [path_complex,map_div₀,map_mul,map_mul,map_sub,map_mul,Complex.conj_ofReal,
    map_ofNat,map_ofNat]
  generalize (amp q:ℂ) = a
  generalize (y:ℂ) = b at *
  generalize conj z = w at *
  field_simp
  ring_nf
  linear_combination 8*(4*a^2*b-2*a^3*b*z-2*a^3*b*w+a^4*b*(z*w+1)-2*a^3*b^2)*l

set_option maxHeartbeats 800000 in
public lemma path_slice (t : q.Prime) (h : 0 < y) (e : ‖z‖=1) :
    Rotation.slice 1 1 (Inner.cauchy (path q y)) (Deform.radius q*z) =
      ((π:ℂ)*y/amp q) * (ratio (amp q) y 1 z * conj (ratio (amp q) y 2 z)) := by
  have g : Deform.radius q = (amp q:ℂ) := by
    rw [amp,Deform.radius,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have a : ‖(amp q:ℂ)*z‖ < 1 := by rw [←g,norm_mul,e,mul_one];exact Inner.radius_strict t
  have w : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,e];norm_num
  have i := Complex.ofReal_ne_zero.mpr h.ne'
  have j := Complex.ofReal_ne_zero.mpr (a_pos t.pos).ne'
  rw [Rotation.slice,Rotation.main_block,Finset.sum_singleton,Finset.sum_singleton,
    Product.particle,g,one_mul,main_value Affine.first_period a.le,main_d a,Inner.cauchy,
    factor q h e,ratio,ratio]
  simp only [map_div₀,map_mul,map_sub,map_ofNat,map_one,Complex.conj_ofReal,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  generalize (amp q:ℂ) = c at *
  generalize (y:ℂ) = b at *
  generalize conj z = u at *
  have r : (π:ℂ)*(c*z)*((1-c*z)/2)*(c*u*(2-c*u)/4) =
      (π:ℂ)*c^2/8*(1-c*z)*(2-c*u) := by
    linear_combination (π:ℂ)*c^2/8*(1-c*z)*(2-c*u)*w
  rw [r,mul_inv,mul_inv]
  field_simp

public theorem evaluate (t : q.Prime) (h : y ∈ Ioo 0 1) :
    (baseKernel q (Inner.cauchy (path q y))).re =
      π*y/amp q * (2+(y-amp q)*(2*y-amp q)/(1-y^2)) := by
  have a : baseKernel q (Inner.cauchy (path q y)) =
      ((π:ℂ)*y/amp q)*circleAverage
        (fun z ↦ ratio (amp q) y 1 z*conj (ratio (amp q) y 2 z)) 0 1 := by
    rw [baseKernel,Deform.kernel,RadialSum.average,Finset.sum_range_one,pow_zero,one_mul,
      Nat.cast_one,div_one,Deform.mean,← smul_eq_mul,← Real.circleAverage_fun_smul]
    exact Real.circleAverage_congr_sphere fun z e ↦ path_slice t h.1 (by simpa using e)
  rw [a,poisson _ h,←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_mul,
    Complex.ofReal_re]

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
