module

public import MandelbrotArea.ReciprocalTranslate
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
# Local linearization with a relative translation error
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

public lemma linear_error (p : 1 < R) (s : 0 ≤ B) (e : f 0 = 0)
    (b : ∀ t : ℂ, ‖t‖ < R → AnalyticAt ℂ f t ∧ ‖f t‖ ≤ B*‖t‖) :
    ‖f 1 - deriv f 0‖ ≤ (B+‖deriv f 0‖)/R := by
  have u := zero_lt_one.trans p
  have d (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : ‖dslope f 0 z‖ ≤ B := by
    have a := sub_smul_dslope f 0 z
    rw [sub_zero,e,sub_zero,smul_eq_mul] at a
    by_cases k : z = 0
    · rw [k,dslope_same]
      have m : MapsTo f (ball 0 R) (closedBall (f 0) (B*R)) := by
        rw [e]
        intro w l
        have y := mem_ball_zero_iff.mp l
        exact mem_closedBall_zero_iff.mpr
          ((b _ y).2.trans (mul_le_mul_of_nonneg_left y.le s))
      have j := Complex.norm_deriv_le_div_of_mapsTo_ball
        (fun w l ↦ (b w (mem_ball_zero_iff.mp l)).1.differentiableAt.differentiableWithinAt) m u
      rwa [mul_div_cancel_right₀ _ u.ne'] at j
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr k)).mp
    rw [← norm_mul,a,mul_comm]
    exact (b z (mem_ball_zero_iff.mp hz)).2
  have n : MapsTo (dslope f 0) (ball 0 R) (closedBall (dslope f 0 0) (B+‖deriv f 0‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,dslope_same]
    exact (norm_sub_le _ _).trans (add_le_add (d z hz) le_rfl)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun x hx ↦ (b x (mem_ball_zero_iff.mp hx)).1.dslope.differentiableAt.differentiableWithinAt)
    n (show (1:ℂ) ∈ ball 0 R from mem_ball_zero_iff.mpr (by simpa))
  have v := sub_smul_dslope f 0 1
  rw [sub_zero,one_smul,e,sub_zero] at v
  rwa [dist_eq_norm,v,dslope_same,dist_zero_right,norm_one,mul_one] at h

namespace Sheet
variable (h : Sheet f) {s : ℝ}
include h

/-- Small translations can be added in the common coordinate, with
an error proportional to the step times its distance to the origin. -/
public theorem translate (p : 0 < s) (v : 3*‖b‖ < s*‖deriv f 0‖)
    (q : ‖z‖+s < 1/4) :
    ∃ w, ‖w-z‖ ≤ s ∧ f w = f z + b ∧
      ‖w-z-b/deriv f 0‖ ≤ 6*s*(‖z‖+s) := by
  have x := h.change_inner p v (1:ℂ) (z:=z) (by simpa using q.le)
  simp only [norm_one,one_mul] at x
  refine ⟨change f z b 1+z,by rw [add_sub_cancel_right];exact x.2.1,x.2.2,?_⟩
  rw [add_sub_cancel_right]
  let r := (1/4:ℝ)/(‖z‖+s)
  have d : 0 < ‖z‖+s := by positivity
  have j := linear_error (f:=change f z b) (R:=r) ((one_lt_div d).mpr q) p.le
    (h.change_at z b).1 (fun t l ↦ by
      obtain ⟨g,k,_⟩ := h.change_inner (z:=z) p v t ((lt_div_iff₀ d).mp l).le
      exact ⟨g,by rwa [mul_comm]⟩)
  rw [(h.change_at z b).2] at j
  refine j.trans ?_
  have l : 3*‖b/deriv f 0‖ < s := by
    rw [norm_div,← mul_div_assoc,div_lt_iff₀ (norm_pos_iff.mpr h.regular)]
    exact v
  unfold r
  rw [div_div_eq_mul_div,div_le_iff₀ (by norm_num)]
  linarith only [mul_lt_mul_of_pos_right l d,mul_pos p d]

end Sheet

public lemma Sheet.growth_error (h : Sheet f) (w : ‖z‖ < 1/2) :
    ‖f z-f 0-deriv f 0*z‖ ≤ 10*‖deriv f 0‖*‖z‖^2 := by
  by_cases k : z = 0
  · simp [k]
  have d := norm_pos_iff.mpr k
  let G (t : ℂ) := f (t*z)-f 0
  have u : deriv G 0 = deriv f 0*z := by
    have x := (hasDerivAt_id' (0:ℂ)).mul_const z
    have g : HasDerivAt f (deriv f 0) ((fun r : ℂ ↦ r*z) 0) := by
      simpa using (h.analytic 0 Charts.center_mem).differentiableAt.hasDerivAt
    simpa only [G,comp_def,one_mul] using ((g.comp 0 x).sub_const (f 0)).deriv
  have y := linear_error (f:=G) (B:=4*‖deriv f 0‖*‖z‖) (R:=(1/2)/‖z‖)
    ((one_lt_div d).mpr w) (by positivity) (by simp [G])
  have b (t : ℂ) (l : ‖t‖ < 1/2/‖z‖) :
      AnalyticAt ℂ G t ∧ ‖G t‖ ≤ 4*‖deriv f 0‖*‖z‖*‖t‖ := by
    have p : ‖t*z‖ < 1/2 := by rw [norm_mul];exact (lt_div_iff₀ d).mp l
    have e : ‖t*z‖ < 1 := by linarith
    refine ⟨((h.analytic _ (mem_ball_zero_iff.mpr e)).comp (f:=fun r : ℂ ↦ r*z)
      (analyticAt_id.mul analyticAt_const)).sub analyticAt_const,?_⟩
    refine (Univalent.growth h.analytic h.inj e).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr e))]
    have j : 1 ≤ 4*(1-‖t*z‖)^2 := by nlinarith
    have m := mul_le_mul_of_nonneg_left j (show 0 ≤ ‖deriv f 0‖*‖z‖*‖t‖ by positivity)
    rw [norm_mul] at m ⊢
    linarith only [m]
  specialize y b
  rw [u,norm_mul,div_div_eq_mul_div,show G 1 = f z-f 0 by simp [G]] at y
  exact y.trans_eq (by ring)

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
