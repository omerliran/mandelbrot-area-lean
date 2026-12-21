module

public import MandelbrotArea.SurgeryShadowPaths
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
# Uniform bounds for every derivative tail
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

public lemma exact_product (a : ℂ) (j k : ℕ) :
    product a j k = mulAt a (critical j a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [product,ih,mulAt_step,point,critical_eq,critical_eq,← iterate_add_apply,
      Nat.add_comm k j]

public lemma derivative (a : ℂ) (j n : ℕ) :
    deriv ((quad a)^[n-j]) (critical j a) = tail n j a := by
  rw [tail,exact_product,(state _ _ _).2.deriv]
  rfl

public theorem Model.tail_bound (h : Model a n X D G E) (l : j ≤ n) :
    ‖tail n j a‖*‖D j‖ ≤ 16*‖D n‖ := by
  have p : 0 < ‖D j‖/64 := div_pos (norm_pos_iff.mpr (h.nonzero _ l)) (by norm_num)
  have W : MapsTo ((quad a)^[n-j]) (ball (critical j a) (‖D j‖/64))
      (closedBall ((quad a)^[n-j] (critical j a)) (‖D n‖/4)) := by
    intro z y
    have d := h.orbit_bound l le_rfl (mem_ball.mp y).le
    have f := h.orbit_bound l le_rfl (z:=critical j a) (by rw [dist_self];positivity)
    rw [← dist_eq_norm] at d f
    exact mem_closedBall.mpr ((dist_triangle_right _ _ (X n)).trans
      (by linarith only [d,f]))
  have H := (le_div_iff₀ p).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    ((iterate_entire a (n-j)).mono (subset_univ _)).differentiableOn W p)
  rw [derivative] at H
  linarith only [H]
end Shadow

end
end MandelbrotArea.Periods.Surgery
