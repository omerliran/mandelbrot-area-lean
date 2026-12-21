module

public import MandelbrotArea.TraceTubeMeasure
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

/-!
# An exterior estimate uniform over critical graphs of every degree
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

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

@[expose] public def outside := ball (0:ℂ) 3 \ M

public lemma exterior (c : ℂ) (p : c ∈ outside) (n : ℕ) : NoShort c n :=
  fun q _ t ↦ p.2 (test_subset q t)

public lemma exterior_norm (c : ℂ) (p : c ∈ outside) : ‖c‖ ≤ 3 :=
  (mem_ball_zero_iff.mp p.1).le

public theorem exterior_mass (u : 0 < h) (l : depth h ≤ n) (a : Measurable f) :
    mass n (near outside f (radius h)) ≤
      2 * (ENNReal.ofReal (envelope h) * NNReal.pi ^ 2) :=
  both u (measurableSet_ball.diff M_measurable)
    (fun c p ↦ exterior c p _) exterior_norm l a

public lemma critical_continuous (j : ℕ) : Continuous (critical j) := by
  have g := (joint j).comp (continuous_id.prodMk continuous_id)
  exact g.congr fun c ↦ (critical_eq ..).symm

/-- The depth n of the pullback need only dominate the scale h.
The time j of the orbit in the center of the tube is unrestricted. -/
public theorem critical_mass (u : 0 < h) (l : depth h ≤ n) (j : ℕ) :
    mass n (near outside (critical j) (radius h)) ≤
      2 * (ENNReal.ofReal (envelope h) * NNReal.pi ^ 2) :=
  exterior_mass u l (critical_continuous j).measurable
end Tube

end
end MandelbrotArea.Periods.Backward
