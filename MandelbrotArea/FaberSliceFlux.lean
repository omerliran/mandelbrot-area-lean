module

public import MandelbrotArea.FaberSliceRoot
public import MandelbrotArea.FaberSliceEnds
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
# Two telescoping differences for a translated square-root pair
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
namespace Slice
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
open Bernoulli (p)

@[expose] public def flow (d n : ℕ) :=
  4*(n:ℝ)*(n+d)*root n*root (n+d)

@[expose] public def primitive (d n : ℕ) := (4*(n:ℝ)+2*d-3)*flow d n

public lemma flow_succ (d n : ℕ) :
    flow d (n+1) = p n*p (n+d) := by
  rw [flow,show n+1+d=n+d+1 by omega,root_succ,root_succ]
  push_cast
  field_simp
  ring

public lemma flow_value (d n : ℕ) :
    flow d (n+1) = (1-2*(n:ℝ))*(1-2*((n:ℝ)+d))*root n*root (n+d) := by
  rw [flow_succ,← unit_root n,← unit_root (n+d),Nat.cast_add]
  ring

public lemma diff_flow (d n : ℕ) :
    flow d (n+1)-flow d n = (1-4*(n:ℝ)-2*d)*root n*root (n+d) := by
  rw [flow_value,flow]
  ring

public lemma diff_primitive (d n : ℕ) :
    primitive d (n+1)-primitive d n = (1-4*(d:ℝ)^2)*root n*root (n+d) := by
  rw [primitive,primitive,flow_value,flow,Nat.cast_succ]
  ring

public lemma flow_limit (d : ℕ) : Tendsto (flow d) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [flow_succ] using pair_limit d

public lemma primitive_limit (d : ℕ) : Tendsto (primitive d) atTop (𝓝 (4/π)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have v := ((scaled_limit d).const_mul 2).add ((pair_limit d).const_mul (2*(d:ℝ)-1))
  rw [mul_zero,add_zero,show 2*(2/π)=4/π by ring] at v
  exact v.congr' (Eventually.of_forall fun n ↦ by simp only [primitive,flow_succ,Nat.cast_succ];ring)
end Slice
end
end MandelbrotArea.Faber
