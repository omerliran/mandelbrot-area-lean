module

public import MandelbrotArea.SurgeryMarginPath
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
# Two-point multiplier depth away from the component center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public theorem compare (z₀ : ‖z‖ = 1) (h : ball (ray a z s) R ⊆ H.val) (r : 0 < R)
    (p : 0 ≤ α) (l : α ≤ β) (v : β < 1) :
    (1+α)*(1-β)*Tangent.depth H (ray a z (s-R*β)) ≤
      (1-α)*(1+β)*Tangent.depth H (ray a z (s-R*α)) := by
  let F : ℂ → ℂ := fun y ↦ ray a z s - (R:ℂ)*y*z
  have m : MapsTo F Renorm.disk H.val := by
    intro y b
    apply h
    have k := mem_ball_zero_iff.mp b
    rw [mem_ball,dist_eq_norm]
    dsimp only [F]
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,z₀,mul_one,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg r.le]
    exact mul_lt_of_lt_one_right r k
  have analytic : AnalyticOnNhd ℂ (Tangent.mark H ∘ F) Renorm.disk :=
    fun y b ↦ (Tangent.analytic (m b)).comp (analyticAt_const.sub
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const))
  have u : MapsTo (Tangent.mark H ∘ F) Renorm.disk Renorm.disk := fun y b ↦
    mem_ball_zero_iff.mpr (Tangent.inside (m b)).1
  have e (t : ℝ) : F t = ray a z (s-R*t) := by
    unfold F ray
    push_cast
    ring
  have y := Parabola.pick analytic u p l v
  simpa only [comp_apply,e,Tangent.depth] using y

public lemma weighted (z₀ : ‖z‖ = 1) (h : ball (ray a z s) R ⊆ H.val) (r : 0 < R)
    (p : 0 ≤ α) (l : α ≤ β) (v : β < R) :
    (R+α)*(R-β)*Tangent.depth H (ray a z (s-β)) ≤
      (R-α)*(R+β)*Tangent.depth H (ray a z (s-α)) := by
  have k := compare z₀ h r (div_nonneg p r.le) (div_le_div_of_nonneg_right l r.le)
    ((div_lt_one r).mpr v)
  rw [mul_div_cancel₀ _ r.ne',mul_div_cancel₀ _ r.ne'] at k
  field_simp at k
  linarith only [k]

end Margin

end
end MandelbrotArea.Periods.Surgery
