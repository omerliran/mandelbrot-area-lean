module

public import MandelbrotArea.FaberProfileLift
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
/-!
# Each layer is the exterior expansion of a polynomial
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
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

/-- Polynomial coefficient of the formal inverse at the dynamical
parameter c. The index is the order before passing to odd powers. -/
@[expose] public def polynomial (d : ℕ) (c : ℂ) :=
  level (2:ℂ)⁻¹ c 1 d

@[expose] public def regular (d : ℕ) (z : ℂ) :=
  level (2:ℂ)⁻¹ (cascade 2 0 z) z d

public lemma polynomial_analytic (d : ℕ) (c : ℂ) : AnalyticAt ℂ (polynomial d) c :=
  level_analytic analyticAt_const analyticAt_id analyticAt_const d

public lemma expansion (d : ℕ) : Expansion (polynomial d) (regular d) d := by
  refine ⟨polynomial_analytic d,?_,?_⟩
  · intro z y
    exact level_analytic analyticAt_const (cascade_analytic y).analyticAt analyticAt_id d
  intro z y
  have p : z ≠ 0 := y.2
  have h := homogeneous (2:ℂ)⁻¹ (param z) 1 z d
  rw [one_mul,show param z*z = cascade 2 0 z by
    rw [param,cascade_zero y.1];field_simp] at h
  exact h

public theorem taylor_coeff (d j : ℕ) :
    coeff (regular d) j = PowerSeries.coeff j (layer d) := by
  have e := level_taylor (analyticAt_const (x:=(0:ℂ)) (𝕜:=ℂ) (v:=(2:ℂ)⁻¹))
    (show AnalyticAt ℂ (cascade 2 0) 0 from
      (cascade_analytic (mem_ball_self one_pos)).analyticAt) analyticAt_id d
  rw [taylor_const,taylor_id] at e
  change atOrigin (regular d) = layer d at e
  rw [← e,atOrigin,PowerSeries.coeff_mk]

public lemma taylor_value (m j : ℕ) :
    coeff (regular (m+1)) j = value m j := taylor_coeff _ _
end Profile
end
end MandelbrotArea.Faber
