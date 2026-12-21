module

public import MandelbrotArea.SurgeryShadowDistinct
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
# Projecting a comparison orbit to locate a critical root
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

@[expose] public def AtPeriod (n p : ℕ) (D : ℕ → ℂ) (B : ℝ) : Prop :=
  16*‖D n‖ ≤ B^(n/p)*‖D (n%p)‖

public lemma Model.price (h : Model a n X D G E) (m : AtPeriod n q D B) :
    ‖tail n (n%q) a‖ ≤ B^(n/q) :=
  le_of_mul_le_mul_right ((h.tail_bound (Nat.mod_le _ _)).trans m)
    (norm_pos_iff.mpr (h.nonzero _ (Nat.mod_le _ _)))

/-- A common index and direction on the parameter circle.
All comparison data may vary from point to point. -/
@[expose] public def Aim (c : ℂ) (n i : ℕ) (R B : ℝ) (v : ℂ) : Prop :=
  i < n ∧ 0 < R ∧ ‖v‖ = 1 ∧
  ∀ a ∈ sphere c R, ∃ X D G E, Model a n X D G E ∧
    3*‖critical i c‖+‖D i‖/64 ≤ projection R c v a (X i-critical i c) ∧
    ∀ q : ℕ, q ∣ i+1 → AtPeriod n q D B

public theorem Aim.root (h : Aim c n i R B v) (u : c ∉ attracting) :
    ∃ z ∈ closedBall c (R/2), critical i z = 0 := by
  obtain ⟨l,p,w,U⟩ := h
  apply interior_zero p w (critical_entire i) (Distortion.noncentral u _)
  intro a e
  obtain ⟨X,D,G,E,T,F,_⟩ := U a e
  have K := projected_error (x:=X i-critical i c) (y:=critical i a-critical i c) p e w
  rw [sub_sub_sub_cancel_right,norm_sub_rev (X i)] at K
  linarith only [F,K,T.critical_bound l.le]
end Shadow

end
end MandelbrotArea.Periods.Surgery
