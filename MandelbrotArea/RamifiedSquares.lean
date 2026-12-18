module

public import MandelbrotArea.RamifiedFloor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform local sections of a two-to-one parameter map
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

@[expose] public def param (a d u : ℂ) := a+d*u^2

@[simp] public lemma param_zero (a d : ℂ) : param a d 0 = a := by simp [param]
@[simp] public lemma param_one (a d : ℂ) : param a d 1 = a+d := by simp [param]

public lemma param_ana (a d z : ℂ) : AnalyticAt ℂ (param a d) z :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))

public lemma param_dist (a d u : ℂ) : dist (param a d u) a = ‖d‖*‖u‖^2 := by
  rw [param,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow]

public lemma param_near (a d : ℂ) (p : ‖u‖ = 3) :
    dist (a+d) (param a d u) ≤ 10*‖d‖ := by
  have y := dist_triangle_right (a+d) (param a d u) a
  rw [param_dist,p,dist_eq_norm (a+d) a,add_sub_cancel_left] at y
  linarith only [y]

public theorem square (p : ‖u‖ = 3) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h disk ∧ h 0 = u ∧
      ∀ v ∈ disk, h v ∈ band ∧ (h v)^2 = u^2+v := by
  have w (v) (m : v ∈ disk) : 8 < ‖u^2+v‖ ∧ ‖u^2+v‖ < 10 := by
    have t := norm_add_le (u^2) v
    have s := norm_sub_le (u^2+v) v
    rw [add_sub_cancel_right,norm_pow,p] at s
    rw [norm_pow,p] at t
    constructor <;> linarith only [s,t,mem_ball_zero_iff.mp m]
  have a : AnalyticOnNhd ℂ (fun v ↦ u^2+v) disk :=
    fun _ _ ↦ analyticAt_const.add analyticAt_id
  obtain ⟨g,k,j,b⟩ := ReturnJet.root_chart a (a := 0) (z := u) (by simp [quad])
    (by
      intro v m
      rw [sub_zero]
      exact norm_pos_iff.mp (lt_trans (by norm_num) (w v m).1))
  refine ⟨g,k,j,fun v m ↦ ?_⟩
  have e := b v m
  rw [quad,add_zero] at e
  have d := w v m
  rw [← e,norm_pow] at d
  exact ⟨⟨by nlinarith [d.1,norm_nonneg (g v)],by nlinarith [d.2]⟩,e⟩

public theorem section_at (a : ℂ) (p : ‖u‖ = 3) (b : d ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (param a d u) ‖d‖) ∧ h (param a d u) = u ∧
      ∀ x ∈ ball (param a d u) ‖d‖, h x ∈ band ∧ param a d (h x) = x := by
  obtain ⟨g,r,l,k⟩ := square p
  let F := fun x ↦ (x-param a d u)/d
  have j : AnalyticOnNhd ℂ F (ball (param a d u) ‖d‖) :=
    fun _ _ ↦ (analyticAt_id.sub analyticAt_const).div analyticAt_const b
  have e : MapsTo F (ball (param a d u) ‖d‖) disk := by
    intro x m
    change (x-param a d u)/d ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff,norm_div,← dist_eq_norm,div_lt_one (norm_pos_iff.mpr b)]
    exact mem_ball.mp m
  refine ⟨g ∘ F,fun x m ↦ (r _ (e m)).comp (j _ m),by simp [F,l],?_⟩
  intro x m
  refine ⟨(k _ (e m)).1,?_⟩
  rw [comp_apply,param,(k _ (e m)).2,mul_add]
  unfold F
  rw [mul_div_cancel₀ _ b,param]
  ring

end
end MandelbrotArea.Periods.Ramified
