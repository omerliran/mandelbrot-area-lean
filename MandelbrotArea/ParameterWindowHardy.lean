module

public import MandelbrotArea.ParameterWindowEnvelope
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# A telescoping inequality for cubic means
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}

public lemma increment {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    (x+y)^3-x^3 ≤ 3*(x+y)^2*y := by
  linarith only [mul_nonneg p (sq_nonneg y),pow_nonneg q 3]

public lemma young {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    3*x^2*y ≤ x^3/4 + 64*y^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-8*y)) (show 0 ≤ x+4*y by positivity)]

public lemma decay {x v : ℝ} (p : 0 ≤ x) (q : 1 ≤ v) :
    (x/v)^3/2 ≤ x^3/v^2 - x^3/(v+1)^2 := by
  have t : 0 < v := by linarith
  field_simp
  linarith only [mul_nonneg (pow_nonneg p 3) (show 0 ≤ 3*v^2-1 by nlinarith)]

public theorem step {x y v : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (r : 1 ≤ v) :
    ((x+y)/v)^3 ≤ 256*y^3 + 4*(x^3/v^2 - (x+y)^3/(v+1)^2) := by
  have t : 0 < v := by linarith
  have u := div_le_div_of_nonneg_right (increment p q) (sq_nonneg v)
  have a := young (show 0 ≤ (x+y)/v by positivity) q
  rw [sub_div,show 3*(x+y)^2*y/v^2=3*((x+y)/v)^2*y by rw [div_pow]; ring] at u
  linarith only [u,a,decay (add_nonneg p q) r]
end Window
end
end MandelbrotArea.Periods
