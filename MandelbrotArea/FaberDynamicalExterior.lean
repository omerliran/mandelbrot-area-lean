module

public import MandelbrotArea.FaberDynamicalCritical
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
# The full coefficient profile at a point of the exterior disk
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
namespace Dynamical

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

@[expose] public def term (m : ℕ) (z : ℂ) := (2*(m:ℝ)+1)*‖regular (m+1) z‖^2
@[expose] public def deficit (z : ℂ) := ‖z‖ * size (param z)

public lemma term_pos (m : ℕ) (z : ℂ) : 0 ≤ term m z := by
  unfold term
  positivity

public lemma term_eq (u : z ∈ punctured) (m : ℕ) :
    term m z = weight (param z) (height (param z)) m := by
  have b := parameter_norm u
  rw [term,(expansion _).relates z u,weight,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_pow,height_norm,b]

public theorem exterior_series (u : z ∈ punctured) :
    HasSum (fun m ↦ term m z) (1-deficit z) := by
  have e := series (height_ne (param z)) (height_norm (param z)).le
  rw [area_region,parameter_norm u] at e
  exact e.congr_fun fun m ↦ term_eq u m

public lemma bounds (u : z ∈ punctured) : deficit z ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (_root_.norm_nonneg _) (div_nonneg measureReal_nonneg Real.pi_pos.le),
    sub_nonneg.mp (HasSum.nonneg (fun _ ↦ term_pos _ _) (exterior_series u))⟩

public lemma on_sphere (p : 0 < R) (q : R < 1) (e : z ∈ sphere 0 R) :
    z ∈ punctured := by
  have t := mem_sphere_zero_iff_norm.mp e
  exact ⟨mem_ball_zero_iff.mpr (t.trans_lt q),norm_pos_iff.mp (p.trans_eq t.symm)⟩
end Dynamical
end
end MandelbrotArea.Faber
