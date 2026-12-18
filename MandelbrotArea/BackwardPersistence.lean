module

public import MandelbrotArea.BackwardObstruction
import Mathlib.Analysis.Complex.Polynomial.Basic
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

/-!
# Moving a chosen landing at one parameter even at a collision
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

public lemma near_square (u z : ℂ) :
    ∃ w : ℂ, w^2 = u ∧ ‖w-z‖^2 ≤ ‖u-z^2‖ := by
  obtain ⟨w,e⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  have k : ‖u-z^2‖ = ‖w-z‖*‖w+z‖ := by
    rw [← e,← norm_mul,show (w-z)*(w+z) = w^2-z^2 by ring]
  rw [k]
  rcases le_total ‖w-z‖ ‖w+z‖ with v|v
  · exact ⟨w,e,by rw [sq]; exact mul_le_mul_of_nonneg_left v (norm_nonneg _)⟩
  · refine ⟨-w,by rwa [neg_sq],?_⟩
    rw [show -w-z = -(w+z) by ring,norm_neg,sq]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)

public theorem motion {a : ℂ} (h : (quad a)^[n] z = 0) :
    ∃ g : ℂ → ℂ, g a = z ∧ ContinuousAt g a ∧ ∀ c, (quad c)^[n] (g c) = 0 := by
  induction n generalizing z with
  | zero =>
    exact ⟨fun _ ↦ 0,h.symm,continuousAt_const,fun _ ↦ rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply] at h
    obtain ⟨g,v,k,u⟩ := ih h
    choose f p q using fun c : ℂ ↦ near_square (g c-c) z
    have s : g a - a = z^2 := by rw [v,quad,add_sub_cancel_right]
    have m := q a
    rw [s,sub_self,norm_zero] at m
    have r : f a = z := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    refine ⟨f,r,?_,fun c ↦ ?_⟩
    · rw [ContinuousAt,r]
      have d : Tendsto (fun c ↦ g c-c) (𝓝 a) (𝓝 (z^2)) := by
        rw [← s]
        exact k.sub (continuousAt_id' a)
      refine Metric.tendsto_nhds.mpr fun ε e ↦ ?_
      filter_upwards [Metric.tendsto_nhds.mp d (ε^2) (by positivity)] with c hc
      rw [dist_eq_norm] at hc ⊢
      nlinarith only [(q c).trans_lt hc,e]
    · rw [iterate_succ_apply,quad,p,sub_add_cancel,u]

public theorem open_landing {a : ℂ} (h : (quad a)^[n] z = 0) (m : ‖mulAt a z n‖ < r) :
    ∀ᶠ c in 𝓝 a, ∃ w, (quad c)^[n] w = 0 ∧ ‖mulAt c w n‖ < r := by
  obtain ⟨g,v,k,u⟩ := motion h
  have w : ContinuousAt (fun c ↦ ‖mulAt c (g c) n‖) a :=
    ((continuous_orbit n).snd.norm.continuousAt.comp ((continuousAt_id' a).prodMk k))
  filter_upwards [w.eventually (gt_mem_nhds (show ‖mulAt a (g a) n‖ < r by rwa [v]))]
    with c hc using ⟨g c,u c,hc⟩

end
end MandelbrotArea.Periods.Backward
