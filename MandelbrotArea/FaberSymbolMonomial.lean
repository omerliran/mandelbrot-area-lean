module

public import MandelbrotArea.FaberSymbolCorrelation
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
# A polynomial test for each higher correlation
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
namespace Symbol
open Dynamical Shifts
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

public lemma shift_sum (k : ℕ) :
    HasSum (fun j ↦ coeff (pray 2) j * conj (coeff (pray 2) (j+(k+1))))
      (-(4:ℂ)*conj (higher (k+1))) := by
  have e := split (k+1)
  rw [ite_eq_right (Nat.succ_ne_zero _)] at e
  have a := (shift_row (k+1) 0).hasSum
  rw [eq_neg_of_add_eq_zero_left e] at a
  have t := (Complex.conjCLE.toContinuousLinearMap.hasSum a).mul_left 4
  change HasSum (fun j ↦ 4 * conj (lag (k+1) (0,j))) (4*conj (-higher (k+1))) at t
  rw [map_neg,mul_neg,← neg_mul] at t
  exact t.congr_fun fun j ↦ (link _ _).symm

public lemma pair_monomial (a : ℂ) (k i : ℕ) :
    paired (fun z ↦ z^k*a) i =
      a * (if k ≤ i then coeff (pray 2) (i-k) else 0) * conj (coeff (pray 2) (i+1)) := by
  have e : (fun z ↦ pray 2 z * (z^k*a)) = fun z ↦ a*(z^k * pray 2 z) := by
    funext z;ring
  rw [paired,e,Reversion.scale (H:=fun z ↦ z^k * pray 2 z) ((analyticAt_id.fun_pow k).fun_mul pray_at),
    coeff_shift pray_at]

public lemma monomial_sum (a : ℂ) (k : ℕ) :
    HasSum (paired (fun z ↦ z^k*a)) (a*(-4*conj (higher (k+1)))) := by
  apply (hasSum_nat_add_iff' k).mp
  rw [Finset.sum_eq_zero (s:=range k) (f:=paired (fun z ↦ z^k*a)) (fun i h ↦ by
    rw [pair_monomial,ite_eq_right (not_le.mpr (Finset.mem_range.mp h)),mul_zero,zero_mul]),
    sub_zero]
  refine ((shift_sum k).mul_left a).congr_fun fun j ↦ ?_
  rw [pair_monomial,ite_eq_left (by omega),Nat.add_sub_cancel,add_assoc,mul_assoc]
end Symbol
end
end MandelbrotArea.Faber
