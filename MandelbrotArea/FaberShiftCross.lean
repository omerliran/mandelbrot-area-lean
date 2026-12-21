module

public import MandelbrotArea.FaberPullInteriorEnergy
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

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Reading a shifted coefficient correlation on an interior circle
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
namespace Shifts
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

public theorem shift_disk (h : AnalyticOnNhd ℂ B (ball 0 1)) (p : 0 ≤ R) (q : R < 1)
    (k : ℕ) :
    HasSum (fun j ↦ coeff B (j+k) * conj (coeff B j) * ((R:ℂ)^2)^(j+k))
      (circleAverage (fun z ↦ conj (z^k) * (‖B z‖^2:ℝ)) 0 R) := by
  have u : AnalyticOnNhd ℂ (fun z ↦ z^k * B z) (ball 0 1) :=
    fun z e ↦ (analyticAt_id.fun_pow k).fun_mul (h _ e)
  have g := cross (disk_series h p q) (disk_series u p q)
  have a := (hasSum_nat_add_iff' k).mpr g
  have b : (∑ i ∈ Finset.range k, coeff B i*(R:ℂ)^i *
      conj (coeff (fun z ↦ z^k * B z) i*(R:ℂ)^i)) = 0 := by
    refine Finset.sum_eq_zero fun i e ↦ ?_
    rw [coeff_shift (h _ (mem_ball_self one_pos)),ite_eq_right
      (not_le.mpr (Finset.mem_range.mp e)),zero_mul,map_zero,mul_zero]
  rw [b,sub_zero] at a
  have E (z : ℂ) : B z * conj (z^k * B z) = conj (z^k) * (‖B z‖^2:ℝ) := by
    rw [map_mul,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [E] at a
  rw [← dilate]
  refine a.congr_fun fun j ↦ ?_
  rw [coeff_shift (h _ (mem_ball_self one_pos)),ite_eq_left (by omega),
    Nat.add_sub_cancel,map_mul,map_pow,Complex.conj_ofReal,pow_right_comm (R:ℂ) 2]
  ring
end Shifts
end
end MandelbrotArea.Faber
