module

public import MandelbrotArea.SurgeryYoungOrbit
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
# An exact equation for the error of the parameter tangent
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

public lemma recenter (s : InfiniteReturns c) (p : 0 < R) (a w : ℂ) (i : ℕ) :
    (quad a)^[i] w = Shadow.line c a i + (R:ℂ)*dyn c i*offset c a w R i := by
  rw [offset,mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') (s.nonzero i))]
  ring

public theorem motion (s : InfiniteReturns c) (p : 0 < R) (a w : ℂ) (n : ℕ) :
    Euler (actual c a R) (offset c a w R) n := by
  intro i _
  have r := Complex.ofReal_ne_zero.mpr p.ne'
  have d := s.nonzero (i+1)
  rw [increment,offset,iterate_succ_apply',recenter s p a w i,div_eq_iff (mul_ne_zero r d)]
  generalize offset c a w R i = z
  have A := Shadow.square_error c a i
  have e : quad a (Shadow.line c a i + (R:ℂ)*dyn c i*z)-Shadow.line c a (i+1) =
      (a-c)^2*deriv (critical i) c^2 +
      2*Shadow.line c a i*((R:ℂ)*dyn c i*z)+((R:ℂ)*dyn c i*z)^2 := by
    rw [quad] at A ⊢
    linear_combination A
  rw [e]
  field_simp
  rw [Shadow.line,dyn_succ]
  ring

public lemma start (c a : ℂ) (R : ℝ) : offset c a a R 0 = 0 := by
  rw [offset,Shadow.line,show deriv (critical 0) c = 1 from (hasDerivAt_id' c).deriv,
    show critical 0 c = c from rfl,mul_one,add_sub_cancel,iterate_zero_apply,sub_self,zero_div]
end Young

end
end MandelbrotArea.Periods.Surgery
