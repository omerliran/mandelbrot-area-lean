module

public import MandelbrotArea.BoundaryLog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# Derivative at a nearest point of the zero level
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

private lemma inward (y z : ℂ) (l : 0 < t) (k : t < 1) :
    let w := z + (t:ℂ) * (y-z)
    dist y w = (1-t)*dist y z ∧ dist w z = t*dist y z := by
  simp only [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg l.le]
  rw [show y-(z+(t:ℂ)*(y-z)) = ((1-t:ℝ):ℂ)*(y-z) by push_cast; ring,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr k).le]
  exact ⟨rfl,trivial⟩

public theorem boundary (u : AnalyticOnNhd ℂ h (ball y R)) (p : 0 < R)
    (l : 0 < (h y).re) (m : ∀ v ∈ ball y R, (h v).re ≠ 0)
    (e : (h z).re = 0) (rz : dist y z = R) (hz : AnalyticAt ℂ h z) :
    (h y).re ≤ 2*R*‖deriv h z‖ := by
  let v := fun t : ℝ ↦ z + (t:ℂ)*(y-z)
  have c : Continuous v := by unfold v; fun_prop
  have q : Tendsto (fun t ↦ 2*R*‖dslope h z (v t)‖) (𝓝[>] (0:ℝ)) (𝓝 (2*R*‖deriv h z‖)) := by
    rw [← dslope_same]
    have ct := continuousAt_dslope_same.mpr hz.differentiableAt
    have f : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 z) := by
      simpa [v] using (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact (ct.tendsto.comp f).norm.const_mul _
  refine ge_of_tendsto q ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hk
  change 0 < t at ht
  obtain ⟨e₁,e₂⟩ := inward y z ht hk
  change dist y (v t) = _ at e₁
  change dist (v t) z = _ at e₂
  rw [rz] at e₁ e₂
  have w : v t ∈ ball y R := mem_ball.mpr (by rw [dist_comm,e₁]; nlinarith)
  have s := inverse u p l m e w
  rw [e₁,← sub_smul_dslope,norm_smul,← dist_eq_norm,e₂] at s
  apply le_of_mul_le_mul_right _ (mul_pos ht p)
  linarith only [s]

end
end MandelbrotArea.LevelLog
