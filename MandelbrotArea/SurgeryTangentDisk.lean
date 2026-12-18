module

public import MandelbrotArea.SurgeryTangentInverse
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
# Sharp comparison of multiplier depth across an arbitrary internal disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tangent

open Edge Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public lemma disk (h : ball x R ⊆ H.val) (t : dist y x < R) :
    (R-dist y x) * depth H x ≤ (R+dist y x) * depth H y ∧
    (R-dist y x) * depth H y ≤ (R+dist y x) * depth H x := by
  have p := dist_nonneg.trans_lt t
  let F : ℂ → ℂ := fun z ↦ x + z*(R:ℂ)
  have m : MapsTo F Renorm.disk H.val := by
    intro z u
    apply h
    have k := mem_ball_zero_iff.mp u
    rw [mem_ball,dist_eq_norm]
    dsimp only [F]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_left p k
  have a : AnalyticOnNhd ℂ (mark H ∘ F) Renorm.disk :=
    fun z v ↦ (analytic (m v)).comp (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  have u : MapsTo (mark H ∘ F) Renorm.disk Renorm.disk := fun z v ↦
    mem_ball_zero_iff.mpr (inside (m v)).1
  let z := (y-x)/(R:ℂ)
  have e : ‖z‖ = dist y x / R := by
    rw [dist_eq_norm,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
  have v : ‖z‖ < 1 := e.trans_lt ((div_lt_one p).mpr t)
  have b := And.intro (distortion a u v) (reverse a u v)
  have f : F z = y := by
    unfold F z
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
    ring
  have g : F 0 = x := by simp [F]
  simp only [comp_apply,f,g,e] at b
  rw [depth,depth]
  field_simp at b
  exact ⟨b.1,b.2.trans_eq (mul_comm _ _)⟩

public theorem half (h : ball x R ⊆ H.val) (p : 0 < R) (t : 2 * dist y x ≤ R) :
    depth H x ≤ 3 * depth H y ∧ depth H y ≤ 3 * depth H x := by
  have e : dist y x < R := by linarith only [p,t]
  have l := depth_pos (h (mem_ball_self p))
  have u := depth_pos (h (mem_ball.mpr e))
  have k := disk h e
  constructor <;> apply le_of_mul_le_mul_left _ p <;>
    linarith only [k.1,k.2,mul_le_mul_of_nonneg_right t l.le,mul_le_mul_of_nonneg_right t u.le]

end Tangent

end
end MandelbrotArea.Periods.Surgery
