module

public import MandelbrotArea.FaberHardyTrace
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
# Exact boundary mass of every odd row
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

@[expose] public def massAt (j k : ℕ) (θ : ℝ) :=
  (2*(k:ℝ)+1)*‖rim j k θ‖^2

public theorem row_total (j : ℕ) :
    ∀ᵐ θ ∂volume.restrict angles, HasSum (fun k ↦ massAt j k θ) (2*(j:ℝ)+1) := by
  filter_upwards [Harmonic.membership,Pull.typical_null] with θ h t
  obtain ⟨b,e⟩ := Mirror.fiber h
  rw [← e] at t
  let c := land θ
  let f := Dynamical.numerator c
  have a := Grunsky.julia_analytic h
  have v := a 0 (mem_ball_self one_pos)
  have u := Grunsky.row a (Dynamical.zero _) (g:=Periods.Renorm.Julia.external c)
    (fun _ w ↦ Dynamical.off w.2 _) (Nat.succ_pos (2*j))
  have s : HasSum (fun i : ℕ ↦ (i:ℝ)*‖Grunsky.matrix f (2*j+1) i‖^2) (2*(j:ℝ)+1) := by
    have w := u.norm b t
    push_cast at w
    exact w.congr_fun fun i ↦ by rw [Grunsky.residual_coeff v]
  have y : Injective (fun k : ℕ ↦ 2*k+1) := fun _ _ g ↦ by dsimp only at g; omega
  have z (k : ℕ) (l : k ∉ Set.range (fun i : ℕ ↦ 2*i+1)) :
      (k:ℝ)*‖Grunsky.matrix f (2*j+1) k‖^2 = 0 := by
    obtain ⟨i,rfl⟩ : ∃ i, k=2*i :=
      ⟨k/2,by have : k ≠ 2*(k/2)+1 := fun g ↦ l ⟨k/2,g.symm⟩; omega⟩
    rw [even_zero v _ (coordinates _).symm,norm_zero,zero_pow (by decide),mul_zero]
  refine ((y.hasSum_iff z).mpr s).congr_fun fun k ↦ ?_
  rw [massAt,rim_norm,plain_eq,Function.comp_apply]
  push_cast
  rfl
end Hardy
end
end MandelbrotArea.Faber
