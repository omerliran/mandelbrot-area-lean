module

public import MandelbrotArea.LevelPeak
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
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# A disk of injectivity near the weighted maximum
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

namespace Peak
variable (m : Peak h a R z d M)
include m

public lemma derivative (l : 0 < M) (t : y ∈ ball z (d/16)) :
    ‖deriv h y‖ ≤ 32*‖deriv h z‖ := by
  let f := fun v ↦ h v - h z
  have p := m.pos l
  have s : closedBall y (d/16) ⊆ closedBall z (d/8) :=
    closedBall_subset_closedBall' (by linarith [mem_ball.mp t])
  have s' : closedBall y (d/16) ⊆ closedBall a R :=
    s.trans ((closedBall_subset_closedBall (by linarith)).trans m.sub)
  have A : AnalyticOnNhd ℂ f (closedBall y (d/16)) :=
    fun w hw ↦ (m.regular w (s' hw)).sub analyticAt_const
  have e : deriv f y = deriv h y := deriv_sub_const (f := h) _
  have i := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (show 0 < d/16 by positivity)
    ((A.mono closure_ball_subset_closedBall).differentiableOn.diffContOnCl)
    (fun _ q ↦ m.size l (s (sphere_subset_closedBall q)))
  rw [e] at i
  exact i.trans_eq (by field_simp; ring)

public lemma variation (l : 0 < M) (t : y ∈ ball z (d/2048)) :
    ‖deriv h y-deriv h z‖ ≤ ‖deriv h z‖/2 := by
  have p := m.pos l
  have s : ball z (d/16) ⊆ closedBall a R :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans m.sub)
  have k : MapsTo (deriv h) (ball z (d/16)) (closedBall (deriv h z) (33*‖deriv h z‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [m.derivative l hw])
  have g := Complex.dist_le_div_mul_dist_of_mapsTo_ball (m.regular.mono s).deriv.differentiableOn
    k (ball_subset_ball (by linarith) t)
  rw [← dist_eq_norm]
  apply g.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (mem_ball.mp t) (m.slope l),mul_pos p (m.slope l)]

public theorem screen (l : 163840 ≤ M) :
    ball (h z) 20 ⊆ h '' ball z (80/‖deriv h z‖) := by
  have e : 0 < M := by linarith
  have p := m.pos e
  have v := m.slope e
  have t : ball z (80/‖deriv h z‖) ⊆ ball z (d/2048) :=
    ball_subset_ball ((div_le_iff₀ v).mpr (by linarith only [l,m.high]))
  have b : ball z (80/‖deriv h z‖) ⊆ closedBall a R :=
    t.trans (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans m.sub))
  have q := Schottky.injective (m.regular.mono b) v (fun _ hv ↦ m.variation e (t hv))
  exact (ball_subset_ball (by field_simp; norm_num)).trans (koebe_quarter' (m.regular.mono b) q)

end Peak

end
end MandelbrotArea.LevelLog
