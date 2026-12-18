module

public import MandelbrotArea.SurgeryHorizonModel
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
# The marked point and the normalized derivative of the transition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


namespace Model

variable (d : Model c p n U W φ ψ f w)
include d

public lemma slight : 0 < slack (1-‖mulAt c p (n+1)‖) ∧
    slack (1-‖mulAt c p (n+1)‖) ≤ (1-‖mulAt c p (n+1)‖)/2 ∧
    slack (1-‖mulAt c p (n+1)‖) ≤ 1/2 :=
  Horizon.slight (sub_pos.mpr d.unit) (sub_le_self 1 (norm_nonneg _))

public lemma upper_mul :
    (1+slack (1-‖mulAt c p (n+1)‖))*‖mulAt c p (n+1)‖ ≤
    1-(1-‖mulAt c p (n+1)‖)/2 := by
  linarith only [d.slight.2.1,mul_le_of_le_one_right d.slight.1.le d.unit.le]

public lemma upper_w : (1-‖mulAt c p (n+1)‖)/2 ≤ 1-‖w‖ := by
  have v := (mem_ball_zero_iff.mp d.inside).le
  have u : 0 ≤ (1+slack (1-‖mulAt c p (n+1)‖))*‖mulAt c p (n+1)‖ :=
    mul_nonneg (add_nonneg zero_le_one d.slight.1.le) (norm_nonneg _)
  linarith only [d.upper,d.upper_mul,mul_le_mul_of_nonneg_left
    (pow_le_one₀ (norm_nonneg _) v (n:=2)) u]

public lemma pick : ‖deriv f (w^2)‖ * (1+‖w‖^2) ≤ 1 := by
  have a := mem_ball_zero_iff.mp (disk_square d.inside)
  have t := (d.analytic.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball
    (d.maps.mono_right ball_subset_closedBall) a
  rw [d.marked,le_div_iff₀ (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) a (by decide : (2:ℕ) ≠ 0))), norm_pow] at t
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _)
    (mem_ball_zero_iff.mp d.inside) (by decide : (2:ℕ) ≠ 0)))
  linarith only [t]

public lemma lower_w : 1/64 ≤ ‖w‖ := by
  have t : ‖deriv f (w^2)‖ ≤ 1 := by
    linarith only [d.pick,mul_nonneg (norm_nonneg (deriv f (w^2))) (sq_nonneg ‖w‖)]
  linarith only [d.lower,d.tangent,mul_le_mul_of_nonneg_left t (norm_nonneg w)]

public lemma gain :
    1 ≤ (1+slack (1-‖mulAt c p (n+1)‖)) * (‖deriv f (w^2)‖ * (1+‖w‖^2)) := by
  have t := d.upper
  rw [← d.tangent] at t
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖w‖ by linarith only [d.lower_w])
  rw [← d.tangent]
  linarith only [t]

end Model

end Horizon

end
end MandelbrotArea.Periods.Surgery
