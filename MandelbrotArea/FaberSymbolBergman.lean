module

public import MandelbrotArea.FaberSymbolLower
public import MandelbrotArea.RadialSumLogVarianceTransform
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
# The disk norm and bounded multipliers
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

@[expose] public def wt (i : ℕ) := ((i:ℝ)+1)⁻¹

public lemma wt_nonneg (i : ℕ) : 0 ≤ wt i := by unfold wt; positivity
public lemma wt_anti : Antitone wt := by
  intro i j e
  unfold wt
  gcongr

@[expose] public def diskCost (f : ℂ → ℂ) (i : ℕ) := wt i*‖coeff f i‖^2

public lemma cost_pos (f : ℂ → ℂ) (i : ℕ) : 0 ≤ diskCost f i :=
  mul_nonneg (wt_nonneg i) (sq_nonneg _)

public lemma scaled_cost (h : AnalyticAt ℂ f 0) (c : ℂ) (i : ℕ) :
    diskCost (fun z ↦ c*f z) i = ‖c‖^2*diskCost f i := by
  rw [diskCost,diskCost,Reversion.scale h,norm_mul,mul_pow,mul_left_comm]

public theorem disk_multiply (g₀ : AnalyticOnNhd ℂ g (ball 0 1))
    (p : 0 < R) (q : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖ ≤ R)
    (h : AnalyticAt ℂ f 0) (n : ℕ) :
    ∑ i ∈ range n, diskCost (fun z ↦ g z*f z) i ≤ R^2 * ∑ i ∈ range n, diskCost f i := by
  let a := (R:ℂ)⁻¹
  have e : ‖a‖ = R⁻¹ := by rw [show a = (R:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg p.le]
  have s : Schur (fun z ↦ a*g z) := by
    refine ⟨(differentiableOn_const _).fun_mul g₀.differentiableOn,fun z u ↦ ?_⟩
    rw [norm_mul,e,inv_mul_le_iff₀ p,mul_one]
    exact q z u
  have v := Schur.contract wt wt_anti wt_nonneg s h n
  have t : AnalyticAt ℂ (fun z ↦ g z*f z) 0 := (g₀ _ (mem_ball_self one_pos)).fun_mul h
  change ∑ i ∈ range n, diskCost (fun z ↦ a*g z*f z) i ≤ ∑ i ∈ range n, diskCost f i at v
  simp_rw [mul_assoc a,scaled_cost t,e,inv_pow] at v
  rwa [← Finset.mul_sum,inv_mul_le_iff₀ (by positivity)] at v
end Symbol
end
end MandelbrotArea.Faber
