module

public import MandelbrotArea.FaberDynamicalEven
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

/-!
# Taylor coefficients of the genuine inverse dynamical coordinate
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

public theorem uniqueness {A B : ℕ → ℂ} (a : A 0 = 1) (b : B 0 = 1)
    (u : ∀ i, Layers.conv A i + (if i=2 then c else 0) = stretch A i)
    (v : ∀ i, Layers.conv B i + (if i=2 then c else 0) = stretch B i)
    (j : ℕ) : A j = B j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [a,b]
    | succ i =>
      have r : stretch A (i+1) = stretch B (i+1) := by
        rw [stretch,stretch,ih _ (by omega)]
      rw [← u,← v,add_left_inj,Layers.ends A a,Layers.ends B b] at r
      have p : ∑ l ∈ range i, A (l+1)*A (i-l) = ∑ l ∈ range i, B (l+1)*B (i-l) := by
        apply Finset.sum_congr rfl
        intro l w
        have e := Finset.mem_range.mp w
        rw [ih (l+1) (by omega),ih (i-l) (by omega)]
      rw [p,add_left_inj] at r
      exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) r

public theorem coefficients (c : ℂ) (j : ℕ) :
    coeff (numerator c) j = stretch (model c) j := by
  apply uniqueness (c:=c) _ _ _ (stretched_eq c)
  · rw [Reversion.zero,zero]
  · rw [stretch,ite_eq_left (by decide),Nat.zero_div]
    exact level.eq_1 ..
  intro i
  rw [← variable_step,compose_square (analytic (by rw [norm_zero];exact height_pos c))]
  rfl

public theorem even (c : ℂ) (j : ℕ) :
    coeff (numerator c) (2*j) = polynomial j c := by
  rw [coefficients,stretch,ite_eq_left (by omega),show 2*j/2=j by omega]
  rfl

public theorem odd (c : ℂ) (j : ℕ) :
    coeff (numerator c) (2*j+1) = 0 := by rw [coefficients,stretch,ite_eq_right (by omega)]
end Dynamical
end
end MandelbrotArea.Faber
