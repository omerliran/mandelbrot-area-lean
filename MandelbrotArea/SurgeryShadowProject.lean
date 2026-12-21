module

public import MandelbrotArea.SurgeryShadowDerivative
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
# One real projection on the boundary controls the disk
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

/-- A lower bound on one real projection extends to the whole disk. -/
public lemma real_lower (p : 0 < R) (f : AnalyticOnNhd ℂ F univ)
    (h : ∀ a ∈ sphere c R, L ≤ (F a).re) (y : z ∈ closedBall c R) :
    L ≤ (F z).re := by
  let H := fun w ↦ Complex.exp (-F w)
  have a : AnalyticOnNhd ℂ H (closure (ball c R)) :=
    fun w _ ↦ (f w (mem_univ _)).neg.cexp
  have d : ‖H z‖ ≤ Real.exp (-L) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      a.differentiableOn.diffContOnCl ?_ (by rwa [closure_ball c p.ne'])
    intro w u
    exact (Complex.norm_exp (-F w)).trans_le
      (Real.exp_le_exp.mpr (neg_le_neg (h w (frontier_ball_subset_sphere u))))
  unfold H at d
  rwa [Complex.norm_exp,Complex.neg_re,Real.exp_le_exp,neg_le_neg_iff] at d

@[expose] public def projection (R : ℝ) (c v a y : ℂ) : ℝ :=
  (((R:ℂ)*v)*(y/(a-c))).re

public lemma projected_error (p : 0 < R) (h : a ∈ sphere c R) (w : ‖v‖ = 1) :
    projection R c v a x - projection R c v a y ≤ ‖x-y‖ := by
  have e : ‖a-c‖ = R := by rwa [← dist_eq_norm,← mem_sphere]
  rw [projection,projection,← Complex.sub_re,← mul_sub,← sub_div]
  apply le_trans (Complex.re_le_norm _)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,w,mul_one,
    norm_div,e,mul_div_cancel₀ _ p.ne']
end Shadow

end
end MandelbrotArea.Periods.Surgery
