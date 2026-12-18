module

public import MandelbrotArea.SurgeryCaptureEntry
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Complex derivative continuity estimates in normalized charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}


public lemma variation (h : ‖z‖ < 1/2) (a : AnalyticOnNhd ℂ f Renorm.disk)
    (u : ∀ w : ℂ, ‖w‖ < 1/2 → ‖deriv f w‖ ≤ B) :
    ‖deriv f z - deriv f 0‖ ≤ 4*B*‖z‖ := by
  have l : ball (0:ℂ) (1/2) ⊆ Renorm.disk := ball_subset_ball (by norm_num)
  have d : DifferentiableOn ℂ (deriv f) (ball 0 (1/2)) :=
    fun _ b ↦ (a _ (l b)).deriv.differentiableAt.differentiableWithinAt
  have m : MapsTo (deriv f) (ball (0:ℂ) (1/2)) (closedBall (deriv f 0) (2*B)) := by
    intro w b
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [u w (mem_ball_zero_iff.mp b),u 0 (by norm_num)])
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball d m (mem_ball_zero_iff.mpr h)
  rw [dist_zero_right,dist_eq_norm] at t
  linarith only [t]

public lemma analytic_variation (h : ‖z‖ < 1/2) (a : AnalyticOnNhd ℂ f Renorm.disk)
    (u : MapsTo f Renorm.disk Renorm.disk) :
    ‖deriv f z-deriv f 0‖ ≤ 8*‖z‖ := by
  rw [show (8:ℝ) = 4*2 by norm_num]
  apply variation h a
  intro w m
  have l : ‖w‖ < 1 := by linarith only [m]
  have q := (a.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball
    (u.mono_right ball_subset_closedBall) l
  exact q.trans ((div_le_iff₀ (show 0 < 1-‖w‖^2 from Flow.positive l)).mpr (by
    linarith only [sq_nonneg ‖f w‖,pow_le_pow_left₀ (norm_nonneg _) m.le 2]))

public lemma univalent_variation (h : ‖z‖ < 1/2) (a : AnalyticOnNhd ℂ g Renorm.disk)
    (u : InjOn g Renorm.disk) :
    ‖deriv g z-deriv g 0‖ ≤ 48*‖deriv g 0‖*‖z‖ := by
  rw [show 48*‖deriv g 0‖ = 4*(12*‖deriv g 0‖) by ring]
  apply variation h a
  intro w m
  have l : ‖w‖ < 1 := by linarith only [m]
  apply (Univalent.derivative_upper a u l).trans
  rw [div_le_iff₀ (pow_pos (sub_pos.mpr l) _)]
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ 1-‖w‖ by linarith only [m]) 3
  rw [mul_comm 12,mul_assoc ‖deriv g 0‖]
  exact mul_le_mul_of_nonneg_left (by linarith only [m,t]) (norm_nonneg _)

end Capture

end
end MandelbrotArea.Periods.Surgery
