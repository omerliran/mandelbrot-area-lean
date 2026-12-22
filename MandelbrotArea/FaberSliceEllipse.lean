module

public import MandelbrotArea.FaberSliceScalar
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
# Simultaneous control of the scalar moment and exterior projections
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

@[expose] public def beta : ℝ := π / 8

public lemma base_zero : Hardy.entry 0 0 0 = -(2:ℂ)⁻¹ := by
  rw [origin_entry,root_succ,Bernoulli.p_zero]
  norm_num

public lemma transform_zero (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    transform s p n 0 = -(2:ℂ)⁻¹ * output s p n := by
  rw [transform,output,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [entry_zero,mul_left_comm]

public lemma corner (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    (density 0:ℂ)*transform s p n 0*conj (Hardy.entry 0 0 0) =
      (beta:ℂ)*output s p n := by
  rw [transform_zero,base_zero,map_neg,map_inv₀,map_ofNat,density,beta]
  push_cast
  ring

public theorem ellipse (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    ‖echo s p n + (beta:ℂ)*output s p n‖^2 ≤
      (portion s p n-beta*‖output s p n‖^2)*(π/2-1-beta) := by
  have a := (hasSum_nat_add_iff' 1).mpr (filtered_mass s p n)
  have b := (hasSum_nat_add_iff' 1).mpr base_mass
  have t := (hasSum_nat_add_iff' 1).mpr (echo_sum s p n)
  rw [Finset.sum_range_one,density,mul_assoc,leading_output] at a
  rw [Finset.sum_range_one,base_zero,norm_neg,norm_inv,density,
    show π/2*(2*((0:ℕ):ℝ)+1)*(‖(2:ℂ)‖⁻¹)^2=beta by norm_num [beta];ring] at b
  rw [Finset.sum_range_one,corner,← neg_add'] at t
  simpa only [norm_neg,beta] using schwarz (w:=fun i ↦ density (i+1))
    (u:=fun i ↦ transform s p n (i+1)) (v:=fun i ↦ Hardy.entry 0 (i+1) 0)
    (fun _ ↦ density_nonneg _) a b t
end Slice
end
end MandelbrotArea.Faber
