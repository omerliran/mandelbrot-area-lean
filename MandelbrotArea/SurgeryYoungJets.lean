module

public import MandelbrotArea.SurgeryYoungEndpoint
public import MandelbrotArea.QuadTransferBend
public import MandelbrotArea.CubicLocation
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

/-!
# The two other primitives as second derivatives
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

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

public lemma spatial (s : InfiniteReturns c) (n : ℕ) :
    deriv (deriv ((quad c)^[n])) c = 2*dyn c n*firstSum c n := by
  have A : QuadTransfer.bend c n = 2*firstSum c n := by
    rw [QuadTransfer.bend,firstSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have a := s.nonzero i
    have b := s.no_center i
    rw [dyn_succ]
    field_simp
  rw [QuadTransfer.second (s.nonzero (n+1)),A]
  ring

public lemma mixed (s : InfiniteReturns c) (n : ℕ) :
    deriv (fun a ↦ dyn a n) c = dyn c n*secondSum c n := by
  induction n with
  | zero =>
    rw [show (fun a ↦ dyn a 0) = fun _ ↦ (1:ℂ) from rfl]
    simp [secondSum]
  | succ n ih =>
    rw [next_change,ih,show secondSum c (n+1) =
      secondSum c n+2*dyn c n*deriv (critical n) c/dyn c (n+1)
        from Finset.sum_range_succ _ _,mul_add (dyn c (n+1)),
      mul_div_cancel₀ _ (s.nonzero (n+1)),dyn_succ]
    ring
end Young

end
end MandelbrotArea.Periods.Surgery
