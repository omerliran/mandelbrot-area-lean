module

public import MandelbrotArea.FaberProfileData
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
/-!
# Taylor expansions on each interior circle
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
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

public lemma dilate (f : ℂ → ℂ) (R : ℝ) :
    circleAverage (fun w ↦ f ((R:ℂ)*w)) 0 1 = circleAverage f 0 R := by
  simp only [Real.circleAverage_def,circleMap_zero,Complex.ofReal_one,one_mul]

public lemma disk_series (h : AnalyticOnNhd ℂ B (ball 0 1)) (p : 0 ≤ R)
    (q : R < 1) (w : ℂ) (e : ‖w‖ = 1) :
    HasSum (fun j ↦ (coeff B j*(R:ℂ)^j)*w^j) (B ((R:ℂ)*w)) := by
  have x : (R:ℂ)*w ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p,e,mul_one]
    exact q
  refine (Complex.hasSum_taylorSeries_on_ball h.differentiableOn x).congr_fun fun j ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul,mul_pow]
  ring

public lemma velocity_analytic (h : AnalyticAt ℂ B z) (d : ℕ) :
    AnalyticAt ℂ (velocity B d) z :=
  (analyticAt_id.mul h.deriv).sub (analyticAt_const.mul h)

public lemma velocity_coeff (h : AnalyticAt ℂ B 0) (d j : ℕ) :
    coeff (velocity B d) j = ((j:ℂ)-d)*coeff B j := by
  have e : velocity B d =
      fun z : ℂ ↦ z^1*deriv B z + (-(d:ℂ))*B z := by
    funext z
    rw [velocity,pow_one,neg_mul,sub_eq_add_neg]
  rw [e,coeff_add (f:=fun z ↦ z^1*deriv B z) (g:=fun z ↦ (-(d:ℂ))*B z)
    ((analyticAt_id.fun_pow 1).fun_mul h.deriv)
    (analyticAt_const.fun_mul h),Reversion.scale h,coeff_shift h.deriv]
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_left (by omega),Nat.add_sub_cancel,Reversion.diff,Nat.cast_succ]
    ring
end Profile
end
end MandelbrotArea.Faber
