module

public import MandelbrotArea.FaberHardyNorm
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

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# An integrable bound for angular products of any two rows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Hardy
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {p : ℝ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

public theorem transpose (j k : ℕ) (θ : ℝ) :
    (2*(k:ℝ)+1)*‖rim j k θ‖ = (2*(j:ℝ)+1)*‖rim k j θ‖ := by
  have h : AnalyticAt ℂ (Dynamical.numerator (land θ)) 0 :=
    Dynamical.analytic (by rw [norm_zero]; exact Dynamical.height_pos _)
  have t := congrArg norm (Grunsky.analytic_symmetry h (Dynamical.zero _)
    (Nat.succ_pos (2*j)) (Nat.succ_pos (2*k)))
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at t
  rw [rim_norm,rim_norm,plain_eq,plain_eq]
  push_cast at t
  exact t

@[expose] public def kernel (j l q k : ℕ) (θ : ℝ) :=
  rim k l θ * conj (spin q θ * rim j k θ)

public lemma bounded (j l q k : ℕ) (θ : ℝ) :
    ‖kernel j l q k θ‖ ≤ massAt j k θ + massAt l k θ := by
  have h : ‖rim k l θ‖ ≤ (2*(k:ℝ)+1)*‖rim l k θ‖ := by
    rw [transpose]
    exact le_mul_of_one_le_left (_root_.norm_nonneg _) (by simp)
  rw [kernel,norm_mul,RCLike.norm_conj,norm_mul,unit_spin,one_mul,massAt,massAt,
    ← mul_add]
  apply (mul_le_mul_of_nonneg_right h (_root_.norm_nonneg _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (‖rim j k θ‖-‖rim l k θ‖),sq_nonneg ‖rim j k θ‖,
    sq_nonneg ‖rim l k θ‖]
end Hardy
end
end MandelbrotArea.Faber
