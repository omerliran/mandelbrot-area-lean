module

public import MandelbrotArea.FaberProjectTail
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
# Recovering the endpoint from the derivative sections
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
namespace BergmanProjection
open ReciprocalRow (series high filtered coeffs factor sectionEnergy)
open Slice
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}


public theorem count_sections (h : HasSum (costAt U) r) :
    HasSum (fun m ↦ weight m * sectionEnergy U (m+1)) r := by
  have a : Summable (uncurry (allocation U)) := by
    refine (summable_prod_of_nonneg (fun x ↦ nonneg U x.1 x.2)).mpr
      ⟨fun i ↦ (fixed U i).summable,?_⟩
    simpa only [uncurry,(fixed U _).tsum_eq] using h.summable
  have e : HasSum (uncurry (allocation U)) r := by
    rw [a.hasSum_iff,a.tsum_prod]
    simp only [uncurry,(fixed U _).tsum_eq,h.tsum_eq]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr e).prod_fiberwise (cutoff U)

@[expose] public def gradient : PS :=
  PowerSeries.mk fun n ↦ ((n:ℂ)+1)*bcoeff 2 (n+1)

public theorem bergman :
    HasSum (costAt gradient) (MandelbrotArea.F 1) := by
  have t : HasSum (fun n : ℕ ↦ (n:ℝ)*‖bcoeff 2 n‖^2) (MandelbrotArea.F 1) :=
    expectation.congr_fun fun n ↦ (Slice.term n).symm
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero] at t
  refine t.congr_fun fun n ↦ ?_
  have e : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa using Complex.norm_natCast (n+1)
  rw [costAt,gradient,coeff_mk,norm_mul,e,Nat.cast_succ]
  field_simp

public theorem endpoint :
    HasSum (fun m ↦ weight m * sectionEnergy gradient (m+1)) (MandelbrotArea.F 1) :=
  count_sections bergman
end BergmanProjection
end
end MandelbrotArea.Faber
