module

public import MandelbrotArea.SurgeryYoungControl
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
# The second order error on an interval cut around one step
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

@[expose] public def Local (A : ℕ → ℂ → ℂ) (J : ℕ → ℕ → ℝ) (Z : ℕ → ℂ)
    (i j : ℕ) (C M : ℝ) : Prop :=
  ‖rest A Z i j‖ ≤ C*M*(J i j)^2 ∧ ‖Z j-Z i‖ ≤ 2*M*J i j

public lemma finish (F : Field A₁ J n η) (a : i ≤ j) (l : j ≤ n)
    (d : 0 ≤ J i j) (t : C*J i j ≤ 1) (p : 0 ≤ M)
    (u : ‖Z i‖ ≤ 1) (w : ‖Z i‖+η ≤ M)
    (r : ‖rest A₁ Z i j‖ ≤ C*M*(J i j)^2) : Local A₁ J Z i j C M := by
  have v := (F.size i j a l _ u).trans (mul_le_mul_of_nonneg_left w d)
  refine ⟨r,?_⟩
  unfold rest at r
  linarith only [v,r,norm_sub_norm_le (Z j-Z i) (inc A₁ i j (Z i)),
    mul_le_mul_of_nonneg_right t (mul_nonneg p d)]

public lemma compare (U : Gauge J n τ) (F : Field A₁ J n η) (p : 0 ≤ M)
    (a : i ≤ j) (b : j ≤ k) (d : k ≤ l) (e : l ≤ n)
    (x : ‖Z j‖ ≤ 1) (y : ‖Z i‖ ≤ 1) (w : ‖Z j-Z i‖ ≤ 2*M*J i j) :
    ‖inc A₁ j k (Z j)-inc A₁ j k (Z i)‖ ≤ 2*M*J i l^2 := by
  have g := U.nonneg _ _ (a.trans (b.trans d)) e
  have q := w.trans (mul_le_mul_of_nonneg_left
    (U.mono i i j l le_rfl a (b.trans d) e) (by positivity))
  refine (F.lip j k b (d.trans e) _ _ x y).trans ?_
  have v := mul_le_mul (U.mono i j k l a b d e) q (norm_nonneg _) g
  linarith only [v]

public lemma assemble (p : 0 ≤ M)
    (r : 2*τ^2*C+4 ≤ C)
    (f : ‖x‖ ≤ C*M*(τ*L)^2) (g : ‖y‖ ≤ C*M*(τ*L)^2)
    (u : ‖z‖ ≤ 2*M*L^2) (t : ‖w‖ ≤ 2*M*L^2) :
    ‖x+y+z+w‖ ≤ C*M*L^2 := by
  linarith only [norm_add_le x y,norm_add_le (x+y) z,norm_add_le (x+y+z) w,
    f,g,u,t,mul_le_mul_of_nonneg_right r (show 0 ≤ M*L^2 by positivity)]
end Young

end
end MandelbrotArea.Periods.Surgery
