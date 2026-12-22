module

public import MandelbrotArea.FaberEdgeSum
public import MandelbrotArea.FaberEdgeFirst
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

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Evaluating the square at the endpoint gives the initial weighted row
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
namespace Edge
open Slice
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}
variable {L N u₀ : ℕ} {α β : ℕ → PS}

public lemma moment_right (i : ℕ) :
    moment (2*i+1) (Slice.right i) =
      ∑ k ∈ range (i+1), (2*(k:ℂ))*cf (i-k) (layer k) := by
  unfold moment Slice.right
  simp only [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k t ↦ ?_
  have v := Finset.mem_range.mp t
  simpa only [moment,Nat.cast_mul,Nat.cast_ofNat] using single
    (show 2*k ≤ 2*i+1 by omega) (cf (i-k) (layer k))

public lemma value (i : ℕ) :
    cf i (flow 0) = a 0 i - moment (2*i+1) (Slice.right i) := by
  rw [enough _ (Nat.lt_succ_self i),partialFlux,map_sum,moment_right,
    Layers.recover (L:=i+1) (by rw [show shift 0=1 by decide,mul_one];omega),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k t ↦ ?_
  have v := Finset.mem_range.mp t
  rw [weighted,piece,show shift 0=1 by decide,mul_one,← mul_assoc,coeff_mul_X_pow',
    coeff_mul_X_pow',ite_eq_left (by omega),ite_eq_left (by omega),
    show 1-2*(k:PS)=C (1-2*(k:ℂ)) by rw [map_sub,map_one,map_mul,map_ofNat,map_natCast],
    coeff_C_mul,sub_mul,one_mul]

public theorem at_one_square (i : ℕ) :
    cf i (flow 0) = atOne (2*i+1) (conv poly i) := by
  have K : cf (2*i+1) (conv poly i)=0 := by
    cases i with
    | zero => simp [conv,poly_zero]
    | succ i => exact vanishing (by omega) (by omega)
  have h := by_parts (2*i+1) (conv poly i)
  rw [reduced_square,K,mul_zero,zero_sub] at h
  have D (U V : PS) : moment (2*i+1) (U-V) =
      moment (2*i+1) U - moment (2*i+1) V := by
    simp only [moment,map_sub,mul_sub,Finset.sum_sub_distrib]
  rw [D,show (X:PS)=X^1 from (pow_one _).symm,single (by omega),Nat.cast_one,one_mul] at h
  rw [value,← neg_sub,h,neg_neg]
end Edge
end
end MandelbrotArea.Faber
