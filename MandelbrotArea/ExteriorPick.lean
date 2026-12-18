module

public import MandelbrotArea.ShortMultiplier
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz

/-!
# Schwarz–Pick with values outside the unit disk

The same fractional transformation works for two arguments on
either side, provided they are on the same side.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

open scoped ComplexConjugate

namespace Pick

variable {a b z w : ℂ} {R : ℂ → ℂ}

@[expose] public def swap (a z : ℂ) := (z-a)/(conj a*z-1)

public theorem defect (a z : ℂ) :
    ‖conj a*z-1‖^2 - ‖z-a‖^2 = (‖a‖^2-1)*(‖z‖^2-1) := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_conj,
    map_one,mul_one,mul_comm (conj a) z]
  ring

public lemma interior (s : ‖a‖ < 1) (t : ‖z‖ < 1) :
    ‖z-a‖ < ‖conj a*z-1‖ := by
  have r := defect a z
  nlinarith [norm_nonneg a,norm_nonneg z,norm_nonneg (conj a*z-1),norm_nonneg (z-a),
    mul_pos_of_neg_of_neg (show ‖a‖^2-1 < 0 by nlinarith [norm_nonneg a])
      (show ‖z‖^2-1 < 0 by nlinarith [norm_nonneg z])]

public lemma exterior (s : 1 < ‖a‖) (t : 1 < ‖z‖) :
    ‖z-a‖ < ‖conj a*z-1‖ := by
  have r := defect a z
  nlinarith [norm_nonneg (conj a*z-1),norm_nonneg (z-a),
    mul_pos (show 0 < ‖a‖^2-1 by nlinarith) (show 0 < ‖z‖^2-1 by nlinarith)]

public lemma good (s : ‖z-a‖ < ‖conj a*z-1‖) :
    AnalyticAt ℂ (swap a) z ∧ ‖swap a z‖ < 1 := by
  have d := lt_of_le_of_lt (norm_nonneg _) s
  exact ⟨(analyticAt_id.sub analyticAt_const).fun_div
    ((analyticAt_const.mul analyticAt_id).sub analyticAt_const) (norm_pos_iff.mp d),
    by rw [swap,norm_div,div_lt_one d]; exact s⟩

public lemma twice (s : ‖a‖ < 1) (t : ‖z‖ < 1) : swap a (swap a z) = z := by
  have ne := norm_pos_iff.mp ((norm_nonneg _).trans_lt (interior s t))
  have b := norm_pos_iff.mp ((norm_nonneg _).trans_lt
    (interior s (good (interior s t)).2))
  rw [swap,div_eq_iff b,swap]
  apply mul_right_cancel₀ ne
  rw [sub_mul,div_mul_cancel₀ _ ne,mul_assoc,sub_mul,mul_assoc,div_mul_cancel₀ _ ne]
  ring

public theorem pair (h : AnalyticOnNhd ℂ R (ball 0 1)) (v : ∀ u ∈ ball (0:ℂ) 1, 1 < ‖R u‖)
    (s : w ∈ ball (0:ℂ) 1) (t : z ∈ ball (0:ℂ) 1) :
    (1-‖w‖^2)*(1-‖z‖^2)*‖conj (R w)*R z-1‖^2 ≤
      (‖R w‖^2-1)*(‖R z‖^2-1)*‖conj w*z-1‖^2 := by
  let F := swap (R w) ∘ R ∘ swap w
  have s0 := mem_ball_zero_iff.mp s
  have t0 := mem_ball_zero_iff.mp t
  have b (y : ℂ) (hy : y ∈ ball (0:ℂ) 1) : AnalyticAt ℂ F y ∧ ‖F y‖ < 1 := by
    have e := good (interior s0 (mem_ball_zero_iff.mp hy))
    have k := mem_ball_zero_iff.mpr e.2
    have p := good (exterior (v _ s) (v _ k))
    exact ⟨p.1.comp_of_eq ((h _ k).comp e.1) rfl,p.2⟩
  have e : F 0 = 0 := by simp [F,swap]
  have an : AnalyticOnNhd ℂ F (ball 0 1) := fun _ hz ↦ (b _ hz).1
  have m := Complex.norm_le_norm_of_mapsTo_ball an.differentiableOn
    (fun y hy ↦ mem_closedBall_zero_iff.mpr (b _ hy).2.le) e (good (interior s0 t0)).2
  rw [show F (swap w z) = swap (R w) (R z) by simp [F,twice s0 t0],swap,swap,norm_div,
    norm_div,div_le_div_iff₀ ((norm_nonneg _).trans_lt (exterior (v _ s) (v _ t)))
      ((norm_nonneg _).trans_lt (interior s0 t0))] at m
  have k := pow_le_pow_left₀ (by positivity) m 2
  rw [mul_pow,mul_pow] at k
  rw [show (1-‖w‖^2)*(1-‖z‖^2) = (‖w‖^2-1)*(‖z‖^2-1) by ring,
    ← defect,← defect]
  linarith

end Pick

end NeutralCycle

end
end MandelbrotArea.Periods
