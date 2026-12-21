module

public import MandelbrotArea.FaberDynamicalPole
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

/-!
# The conjugacy equation for the regularized series
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

public lemma segment (h : ‖z‖ < height c) (v : z ≠ 0) :
    external c (z^2) = (external c z)^2+c := by
  have b : _root_.f 2 c (external c z : 𝕊) = (superF 2).ray c (z^2) := by
    rw [external_coe_of_ext (norm_pos_iff.mpr v) h]
    exact (superF 2).ray_eqn (mem_ext_of_norm_lt_p h)
  have k : _root_.f 2 c (external c z : 𝕊) = ↑((external c z)^2+c) :=
    f_f'_iter (d:=2) (c:=c) (z:=external c z) 1
  rw [k] at b
  rw [external,← b,toComplex_coe]

public theorem square (h : ‖z‖ < height c) :
    numerator c (z^2) = numerator c z * numerator c z + z^2*c := by
  by_cases v : z=0
  · simp [v,zero]
  rw [off (pow_ne_zero _ v),off v,segment h v]
  ring

public lemma variable_step (c : ℂ) (j : ℕ) :
    coeff (fun z ↦ numerator c (z^2)) j =
      Layers.conv (coeff (numerator c)) j + (if j=2 then c else 0) := by
  have y : AnalyticAt ℂ (numerator c) 0 := analytic (by rw [norm_zero];exact height_pos c)
  have h : (fun z ↦ numerator c (z^2)) =ᶠ[𝓝 0]
      fun z ↦ numerator c z * numerator c z + z^2*c := by
    filter_upwards [ball_mem_nhds (0:ℂ) (height_pos c)] with z m
    exact square (mem_ball_zero_iff.mp m)
  rw [coeff_congr h,coeff_add (y.fun_mul y)
    (show AnalyticAt ℂ (fun z : ℂ ↦ z^2*c) 0 from
      (analyticAt_id.fun_pow 2).fun_mul analyticAt_const),coeff_mul y y]
  congr 1
  rw [coeff_shift (f:=fun _ ↦ c) analyticAt_const]
  by_cases v : j = 2
  · simp [v,Reversion.zero]
  rw [ite_eq_right v]
  split
  · have f : j-2 ≠ 0 := by omega
    simp [coeff,iteratedDeriv_const,f]
  rfl
end Dynamical
end
end MandelbrotArea.Faber
