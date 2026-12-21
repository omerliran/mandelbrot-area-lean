module

public import MandelbrotArea.SurgeryYoungScale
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
/-!
# Three primitives from the given orbit at one parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

@[expose] public def firstSum (c : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, (dyn c j)^2/dyn c (j+1)

@[expose] public def secondSum (c : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, 2*dyn c j*deriv (critical j) c/dyn c (j+1)

@[expose] public def thirdSum (c : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, (deriv (critical j) c)^2/dyn c (j+1)

@[expose] public def actual (c a : ℂ) (R : ℝ) :=
  scaled (firstSum c) (secondSum c) (thirdSum c) R (a-c)

@[expose] public def offset (c a w : ℂ) (R : ℝ) (i : ℕ) :=
  ((quad a)^[i] w - Shadow.line c a i)/((R:ℂ)*dyn c i)

public lemma increment (c a : ℂ) (R : ℝ) (i : ℕ) (z : ℂ) :
    inc (actual c a R) i (i+1) z =
    (R:ℂ)*((dyn c i)^2/dyn c (i+1))*z^2 +
    (a-c)*(2*dyn c i*deriv (critical i) c/dyn c (i+1))*z +
    (a-c)^2/R*((deriv (critical i) c)^2/dyn c (i+1)) := by
  rw [actual,scaled,step]
  simp only [firstSum,secondSum,thirdSum,Finset.sum_range_succ,← mul_sub,
    add_sub_cancel_left,poly]
end Young

end
end MandelbrotArea.Periods.Surgery
