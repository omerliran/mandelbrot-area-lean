module

public import MandelbrotArea.SurgeryShadowCoverage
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
# A test that allows the terminal model to vanish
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

public lemma Model.exit (h : Model a n X D G E) :
    ‖dyn a (n+1)‖*‖D 0‖ ≤
      32*(‖X n‖+‖D n‖/64)*‖D n‖ := by
  have k := h.tail_bound (Nat.zero_le n)
  rw [tail_zero] at k
  have p : ‖critical n a‖ ≤ ‖X n‖+‖D n‖/64 := by
    linarith only [norm_sub_norm_le (critical n a) (X n),h.critical_bound le_rfl]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  linarith only [mul_le_mul p k (by positivity) (by positivity)]

/-- Stopping at the last value avoids dividing by that value. -/
@[expose] public def Last (c : ℂ) (n : ℕ) (R B : ℝ) (v : ℂ) : Prop :=
  0 < R ∧ ‖v‖ = 1 ∧
  ∀ a ∈ sphere c R, ∃ X D G E, Model a n X D G E ∧
    3*‖critical n c‖+‖D n‖/64 ≤ projection R c v a (X n-critical n c) ∧
    32*(‖X n‖+‖D n‖/64)*‖D n‖ ≤ B*‖D 0‖

public theorem Last.root (h : Last c n R B v) (u : c ∉ attracting) :
    ∃ z ∈ closedBall c (R/2), critical n z = 0 := by
  obtain ⟨p,w,U⟩ := h
  apply interior_zero p w (critical_entire n) (Distortion.noncentral u _)
  intro a e
  obtain ⟨X,D,G,E,T,F,_⟩ := U a e
  have K := projected_error (x:=X n-critical n c) (y:=critical n a-critical n c) p e w
  rw [sub_sub_sub_cancel_right,norm_sub_rev (X n)] at K
  linarith only [F,K,T.critical_bound le_rfl]
end Shadow

end
end MandelbrotArea.Periods.Surgery
