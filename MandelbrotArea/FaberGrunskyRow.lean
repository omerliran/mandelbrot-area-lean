module

public import MandelbrotArea.FaberGrunskyMatch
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
# Constructive Faber rows of all orders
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
namespace Grunsky
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}
open Mirror
variable {s₀ t₀ : ℕ → ℂ}

@[expose] public def principal (i : ℕ) : ℂ := 0^i

@[expose] public def residual (f : ℂ → ℂ) (d : ℕ) := tail (front f d principal) d

@[expose] public def matrix (f : ℂ → ℂ) (d j : ℕ) :=
  coeff (front f d principal) (d+j)

public lemma residual_coeff (a : AnalyticAt ℂ f 0) (d j : ℕ) :
    coeff (residual f d) j = matrix f d j := tail_coeff (front_analytic a _ _) d j

public theorem row (a : AnalyticOnNhd ℂ f (ball 0 1)) (v : f 0 = 1)
    (e : ∀ z ∈ punctured, f z = z*g z) (p : 0 < d) :
    Mirror.Row g (poly f d principal) d (residual f d) := by
  have h := a 0 (mem_ball_self one_pos)
  have r := front_analytic h d principal
  have m (j : ℕ) (l : 0 < j) (b : j < d) : coeff (front f d principal) j = 0 := by
    rw [prescribed h v _ b,principal,zero_pow l.ne']
  have k : front f d principal 0 = 1 := by
    rw [← Reversion.zero (front f d principal),prescribed h v principal p,principal,pow_zero]
  refine ⟨p,poly_entire f d principal,fun z w ↦ tail_analytic (front_analytic (a z w) _ _) _,?_⟩
  intro z t
  have L := tail_recover r m p z
  rw [k,expression (e z t)] at L
  apply mul_left_cancel₀ (pow_ne_zero d (show z ≠ 0 from t.2))
  rw [Function.comp_apply,singular,mul_add,
    mul_inv_cancel₀ (pow_ne_zero d (show z ≠ 0 from t.2)),residual,L,add_sub_cancel]
end Grunsky
end
end MandelbrotArea.Faber
