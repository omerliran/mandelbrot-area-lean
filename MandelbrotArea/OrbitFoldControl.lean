module

public import MandelbrotArea.OrbitFoldSuffix
public import MandelbrotArea.OrbitFoldOne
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
# Quantitative scales for going backwards from records
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace OrbitFold
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Finset (range)
variable {a b v u t r : ℝ} {N M₀ H₀ : ℕ} {f₀ : ℕ → ℝ}

/-- The radius is fixed before choosing a lag. -/
public structure Control (c : ℂ) (k : ℕ) (δ B a u v R : ℝ) : Prop where
  returns : InfiniteReturns c
  delta : 0 < δ
  coeff : 1 ≤ B
  upper : ∀ i m : ℕ, ‖dyn c (i+m)‖ ≤ B*(a*u)^m*‖dyn c i‖
  slack : 1 < u
  loss : 1 < v
  room : v*u^(k+1) ≤ a
  radius : 0 < R
  small : v*R ≤ (v-1)*δ*(1/(2*B))^(k+1)

namespace Control

variable (ctl : Control c k δ B a u v R)
include ctl

public lemma base : 1 < a :=
  ctl.loss.trans_le ((le_mul_of_one_le_right (zero_lt_one.trans ctl.loss).le
    (one_le_pow₀ ctl.slack.le)).trans ctl.room)

public lemma shorten (h : RecordAt (score c a i) (n+m))
    (d₀ : 0 ≤ d)
    (D : d*‖dyn c (i+(n+m))‖ ≤ v^m*R*‖dyn c (i+n)‖) :
    d*(u^(k+1))^m ≤ R := by
  have V := zero_lt_one.trans ctl.loss
  have U := zero_lt_one.trans ctl.slack
  have J := norm_pos_iff.mpr (ctl.returns.nonzero (i+n))
  apply le_of_mul_le_mul_left _ (pow_pos V m)
  apply le_of_mul_le_mul_right _ J
  calc
    _ = d*((v*u^(k+1))^m*‖dyn c (i+n)‖) := by rw [mul_pow];ring
    _ ≤ d*(a^m*‖dyn c (i+n)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ctl.room m) J.le) d₀
    _ ≤ d*‖dyn c (i+(n+m))‖ :=
      mul_le_mul_of_nonneg_left (suffix (zero_lt_one.trans ctl.base) h) d₀
    _ ≤ _ := D

end Control
end OrbitFold
end
end MandelbrotArea.Periods
