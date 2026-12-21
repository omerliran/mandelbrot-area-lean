module

public import MandelbrotArea.SurgeryYoungSew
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
# Doubling the initial bound on small intervals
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

public theorem small (U : Gauge J n τ) (F : Field A₁ J n η) (h : Euler A₁ Z n)
    (p : 0 ≤ η) (s : 0 ≤ C) (r : 2*τ^2*C+4 ≤ C)
    (a : i ≤ j) (b : j ≤ n) (v : C*J i j ≤ 1)
    (w : 2*(‖Z i‖+η) ≤ 1) :
    ‖Z j‖+η ≤ 2*(‖Z i‖+η) := by
  have e : 4 ≤ C := by
    linarith only [r,show 0 ≤ 2*τ^2*C by positivity]
  have P : 0 ≤ 2*(‖Z i‖+η) := by positivity
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have q := U.nonneg i j a b
    have t : 4*J i j ≤ 1 := (mul_le_mul_of_nonneg_right e q).trans v
    have W (l) (u : i ≤ l) (d : l < j) : ‖Z l‖ ≤ 1 ∧ ‖Z l‖+η ≤ 2*(‖Z i‖+η) := by
      have X := (mul_le_mul_of_nonneg_left (U.mono i i l j le_rfl u d.le b) s).trans v
      have H := ih l d u (d.le.trans b) X
      exact ⟨by linarith only [H,w,p],H⟩
    have B := (sew U F h P s r a b v W).2
    linarith only [B,norm_sub_norm_le (Z j) (Z i),
      mul_le_mul_of_nonneg_left t (show 0 ≤ ‖Z i‖+η by positivity)]

public lemma single (U : Gauge J n τ) (F : Field A₁ J n η)
    (h : Euler A₁ Z n) (p : 0 ≤ η) (q : J 0 n ≤ K) (d : i < n)
    (v : ‖Z i‖+η ≤ 1) : ‖Z (i+1)‖+η ≤ (1+K)*(‖Z i‖+η) := by
  have g := (U.mono 0 i (i+1) n (Nat.zero_le _) (Nat.le_succ _) d le_rfl).trans q
  have b := (F.size i (i+1) (Nat.le_succ _) d (Z i)
    (by linarith only [p,v])).trans
      (mul_le_mul_of_nonneg_right g (show 0 ≤ ‖Z i‖+η by positivity))
  rw [h i d]
  linarith only [b,norm_add_le (Z i) (inc A₁ i (i+1) (Z i))]
end Young

end
end MandelbrotArea.Periods.Surgery
