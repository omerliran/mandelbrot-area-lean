module

public import MandelbrotArea.SurgeryShadowLastWindow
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
# An affine comparison determined by the initial orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}

@[expose] public def line (c a : ℂ) (i : ℕ) : ℂ :=
  critical i c + (a-c)*deriv (critical i) c

@[expose] public def frame (X : ℕ → ℂ) (d : ℂ) : ℕ → ℂ
  | 0 => d
  | i+1 => 2*X i*frame X d i

@[expose] public def coefficient (D : ℕ → ℂ) (i : ℕ) :=
  (D i)^2/D (i+1)

@[expose] public def remainder (c a : ℂ) (D : ℕ → ℂ) (i : ℕ) :=
  (a-c)^2*deriv (critical i) c ^ 2 / D (i+1)

public lemma square_error (c a : ℂ) (i : ℕ) :
    quad a (line c a i) = line c a (i+1)+(a-c)^2*deriv (critical i) c ^ 2 := by
  have q : critical (i+1) c = (critical i c)^2+c := by
    rw [critical_eq,critical_eq,iterate_succ_apply'];rfl
  rw [line,line,param_succ,q,quad]
  ring

public lemma line_model (b : ∀ i ≤ n, D i ≠ 0)
    (f : ∀ i < n, D (i+1) = 2*line c a i*D i)
    (h : Bounds (coefficient D) (remainder c a D) n) :
    Model a n (line c a) D (coefficient D) (remainder c a D) := by
  refine ⟨b,?_,f,?_,?_,h⟩
  · rw [line,show deriv (critical 0) c = 1 from (hasDerivAt_id' c).deriv,
      show critical 0 c = c from rfl,mul_one,add_sub_cancel,sub_self,norm_zero]
    positivity
  · intro i t
    rw [coefficient,mul_div_cancel₀ _ (b _ t)]
  intro i t
  rw [remainder,mul_div_cancel₀ _ (b _ t),square_error]
end Shadow

end
end MandelbrotArea.Periods.Surgery
