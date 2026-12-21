module

public import MandelbrotArea.FaberLacunaryEdge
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
# The weighted derivative of the layer series
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Reverse
open Symbol Lacunary
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p' q L t' : ℕ}

open Periods.Susceptibility (atOrigin origin_mul)
local notation "A" => cascadeSeries 0

local notation "PP" => PowerSeries PS
local notation "Y" => (PowerSeries.X : PP)
variable {Δ Λ Γ : PP} {r' s' t₂ l' a' : ℕ}

/-- The series in the layer index with parameter-series coefficients. -/
@[expose] public def row : PP := PowerSeries.mk layer

@[expose] public def flux := row - 2 * derivative row * Y

public lemma row_coeff (i : ℕ) : cf i row = layer i := coeff_mk _ _

public lemma row_zero : constantCoeff row = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,row_coeff,layer_zero]

public lemma flux_zero : constantCoeff flux = 1 := by
  rw [flux,map_sub,row_zero,map_mul,constantCoeff_X,mul_zero,sub_zero]

public lemma flux_coeff (i : ℕ) : cf i flux = (1-2*(i:PS))*layer i := by
  cases i with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,flux_zero,layer_zero,Nat.cast_zero,mul_zero,sub_zero,
      mul_one]
  | succ i =>
    rw [flux,map_sub,row_coeff,show 2*derivative row*Y = 2*derivative row*Y^1 by rw [pow_one],
      coeff_mul_X_pow,two_mul,map_add,coeff_derivative,row_coeff,Nat.cast_succ]
    ring

public lemma flux_derivative {R : Type} [CommRing R] (row : PowerSeries R) (i : ℕ) :
    ((i+1:ℕ):PowerSeries R) * ((row-2*derivative row*X) * row^(2*i+1)) =
      ((i+1:ℕ):PowerSeries R) * row^(2*(i+1)) - derivative (row^(2*(i+1))) * X := by
  rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    show 2*(i+1)-1 = 2*i+1 by omega]
  rw [show 2*(i+1) = (2*i+1)+1 by omega,pow_succ]
  push_cast
  ring
end Reverse
end
end MandelbrotArea.Faber
