module

public import MandelbrotArea.ReciprocalPhase
import Mathlib.Analysis.Complex.Schwarz
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Error in translating a point of a univalent disk
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

/-- Translation expressed in the original coordinates of the disk. -/
@[expose] public def change (f : ℂ → ℂ) (z b t : ℂ) :=
  invFunOn f disk (f (t*z)+t*b) - t*z

namespace Sheet
variable (h : Sheet f) {s : ℝ}
include h

public lemma inv_slope :
    HasDerivAt (invFunOn f disk) (deriv f 0)⁻¹ (f 0) := by
  have w : AnalyticAt ℂ (invFunOn f disk) (f 0) := inverse_analytic isOpen_ball h.inj Charts.center_mem (h.analytic _ Charts.center_mem)
  have e : invFunOn f disk ∘ f =ᶠ[𝓝 0] id := by
    filter_upwards [(show IsOpen disk from isOpen_ball).eventually_mem Charts.center_mem] with x k
    exact h.inj.leftInvOn_invFunOn k
  have j := e.deriv_eq
  rw [deriv_comp _ w.differentiableAt (h.analytic _ Charts.center_mem).differentiableAt,
    deriv_id'] at j
  rw [← eq_inv_of_mul_eq_one_left j]
  exact w.differentiableAt.hasDerivAt

public lemma change_at (z b : ℂ) :
    change f z b 0 = 0 ∧ deriv (change f z b) 0 = b / deriv f 0 := by
  have g := h.inj.leftInvOn_invFunOn Charts.center_mem
  refine ⟨by simp [change,g],?_⟩
  have x := (hasDerivAt_id' (0:ℂ)).mul_const z
  have y := (hasDerivAt_id' (0:ℂ)).mul_const b
  have w := (h.analytic _ Charts.center_mem).differentiableAt.hasDerivAt
  have k : HasDerivAt f (deriv f 0) ((fun t : ℂ ↦ t*z) 0) := by simpa using w
  have v : HasDerivAt (invFunOn f disk) (deriv f 0)⁻¹
      ((fun t : ℂ ↦ f (t*z) + t*b) 0) := by simpa using h.inv_slope
  have j := ((v.comp 0 ((k.comp 0 x).add y)).sub x).deriv
  refine j.trans ?_
  have q := h.regular
  field_simp
  ring

public lemma change_inner (p : 0 < s) (v : 3*‖b‖ < s*‖deriv f 0‖)
    (t : ℂ) (q : ‖t‖*(‖z‖+s) ≤ 1/4) :
    AnalyticAt ℂ (change f z b) t ∧ ‖change f z b t‖ ≤ ‖t‖*s ∧
    f (change f z b t+t*z) = f (t*z)+t*b := by
  have d : ‖t*z‖ + ‖t‖*s ≤ 1/4 := by rw [norm_mul,← mul_add];exact q
  have l : t*z ∈ disk := mem_ball_zero_iff.mpr (by linarith [mul_nonneg (norm_nonneg t) p.le])
  obtain ⟨x,m,e⟩ : ∃ x, ‖x-t*z‖ ≤ ‖t‖*s ∧ f x = f (t*z)+t*b := by
    by_cases k : t = 0
    · exact ⟨0,by simp [k]⟩
    apply chart_shift_dist h.analytic h.inj (by positivity) d
    rw [norm_mul, mul_assoc]
    linarith only [mul_lt_mul_of_pos_left v (norm_pos_iff.mpr k)]
  have r : x ∈ disk := mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le x (t*z)])
  have y : invFunOn f disk (f (t*z)+t*b) = x :=
    e ▸ h.inj.leftInvOn_invFunOn r
  have a := inverse_analytic isOpen_ball h.inj r (h.analytic _ r)
  rw [e] at a
  have u : AnalyticAt ℂ (fun t : ℂ ↦ t*z) t := analyticAt_id.mul analyticAt_const
  have g : AnalyticAt ℂ f ((fun r : ℂ ↦ r*z) t) := h.analytic _ l
  have j : AnalyticAt ℂ (fun r : ℂ ↦ f (r*z)+r*b) t :=
    (g.comp (f:=fun r : ℂ ↦ r*z) u).add (show AnalyticAt ℂ (fun r : ℂ ↦ r*b) t from
      analyticAt_id.mul analyticAt_const)
  change AnalyticAt ℂ (invFunOn f disk) ((fun r : ℂ ↦ f (r*z)+r*b) t) at a
  exact And.intro ((a.comp (f:=fun r : ℂ ↦ f (r*z)+r*b) j).sub u) (by
    simp only [change,y,sub_add_cancel]
    exact ⟨m,e⟩)

end Sheet

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
