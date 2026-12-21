module

public import MandelbrotArea.TraceLooseFree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A fixed radius absorbs every quadratic remainder
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- Slack for a quadratic remainder over an exponentially contracting
itinerary. The constants do not depend on the length. -/
public structure Slack (ρ δ A R : ℝ) : Prop where
  pos : 0 < ρ
  one : ρ < 1
  clearance : 0 < δ
  extra : 0 < A
  contraction : (1+A)*ρ < 1
  radius : 0 < R
  cost : R*(1+A)^2 ≤ 2*δ*A*(1-ρ)

public lemma slack (p : 0 < ρ) (u : ρ < 1) (d : 0 < δ) :
    ∃ A R, Slack ρ δ A R := by
  let A := (1-ρ)/2
  have g : 0 < A := by unfold A;linarith
  refine ⟨A,2*δ*A*(1-ρ)/(1+A)^2,p,u,d,g,?_,by have := sub_pos.mpr u;positivity,?_⟩
  · nlinarith only [mul_le_of_le_one_right g.le u.le,u,
      show 2*A = 1-ρ by unfold A;ring]
  exact le_of_eq (div_mul_cancel₀ _ (by positivity))

@[expose] public def allowance (ρ A R : ℝ) (j : ℕ) := R*(1+A*(1-ρ^j))

public lemma Slack.bounds (H : Slack ρ δ A R) (j : ℕ) :
    0 ≤ allowance ρ A R j ∧ allowance ρ A R j ≤ R*(1+A) := by
  have y := H.extra
  have r := H.radius
  have u := H.pos
  have v := sub_nonneg.mpr (pow_le_one₀ (n:=j) u.le H.one.le)
  unfold allowance
  exact ⟨by positivity,mul_le_mul_of_nonneg_left
    (by linarith only [mul_nonneg y.le (pow_nonneg u.le j)]) r.le⟩

public lemma Slack.gap (H : Slack ρ δ A R) (j : ℕ) :
    0 ≤ allowance ρ A R (j+1) - allowance ρ A R j ∧
    (R*(1+A))^2 * ρ^j ≤ (allowance ρ A R (j+1)-allowance ρ A R j) * (2*δ) := by
  have w : allowance ρ A R (j+1) - allowance ρ A R j = R*ρ^j*A*(1-ρ) := by
    unfold allowance
    rw [pow_succ]
    ring
  have p := H.pos
  have r := H.radius
  have a := H.extra
  have d := sub_pos.mpr H.one
  rw [w]
  constructor
  · positivity
  linarith only [mul_le_mul_of_nonneg_right H.cost
    (show 0 ≤ R*ρ^j by positivity)]
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
