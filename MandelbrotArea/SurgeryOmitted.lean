module

public import MandelbrotArea.SurgeryBounded
public import MandelbrotArea.PerturbHarnack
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
# A quantitative disk image alternative via harmonic comparison
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- Positive harmonic comparison for an omitted zero. -/
public lemma puncture_log (a : AnalyticOnNhd ℂ f (ball 0 1))
    (b : 0 < B) (u : ∀ x ∈ ball (0:ℂ) 1, f x ≠ 0)
    (q : ∀ x ∈ ball (0:ℂ) 1, ‖f x‖ < B) (v : ‖w‖ ≤ s) (d : s < 1) :
    (1-s) * Real.log (B/‖f 0‖) ≤ (1+s) * Real.log (B/‖f w‖) := by
  let g := fun z ↦ (f z)⁻¹
  have e : AnalyticOnNhd ℂ g (ball 0 1) :=
    fun z m ↦ (a z m).inv (u z m)
  have l (z) (m : z ∈ ball (0:ℂ) 1) : 1 < B/‖f z‖ :=
    (one_lt_div (norm_pos_iff.mpr (u z m))).mpr (q z m)
  have t (z) (m : z ∈ ball (0:ℂ) 1) : 1 < B * ‖g z‖ := by
    unfold g
    rw [norm_inv,← div_eq_mul_inv]
    exact l z m
  have r := (Perturbation.log_estimate e b t (v.trans_lt d)).2
  simp only [g,norm_inv,← div_eq_mul_inv] at r
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left v 1)
    (Real.log_pos (l 0 (mem_ball_self one_pos))).le).trans
    (r.trans (mul_le_mul_of_nonneg_right (add_le_add_right v 1)
      (Real.log_pos (l w (mem_ball_zero_iff.mpr (v.trans_lt d)))).le))

public theorem tiny_puncture (b : 0 < B) (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (ball 0 1) →
      (∀ x ∈ ball (0:ℂ) 1, f x ≠ 0) → (∀ x ∈ ball (0:ℂ) 1, ‖f x‖ < B) →
      ‖f 0‖ < δ → ∀ w, ‖w‖ ≤ s → ‖f w‖ < ε := by
  let K := (1+s) * Real.log (B/ε) / (1-s)
  refine ⟨B/Real.exp K,by positivity,fun f a u q r w v ↦ ?_⟩
  have o := norm_pos_iff.mpr (u 0 (mem_ball_self one_pos))
  have m := norm_pos_iff.mpr (u w (mem_ball_zero_iff.mpr (v.trans_lt d)))
  have g : Real.exp K < B/‖f 0‖ := (lt_div_iff₀ o).mpr
    (by rw [mul_comm]; exact (lt_div_iff₀ (Real.exp_pos _)).mp r)
  have h := Real.log_lt_log (Real.exp_pos _) g
  rw [Real.log_exp] at h
  replace h := (div_lt_iff₀ (sub_pos.mpr d)).mp h
  by_contra! k
  have t := mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos b m)
    (div_le_div_of_nonneg_left b.le e k)) (show 0 ≤ 1+s by positivity)
  exact h.not_ge (by rw [mul_comm]; exact (puncture_log a b u q v d).trans t)

/-- A moving disk with nonnegligible variation contains a uniform
neighborhood of its value at zero. No injectivity assumption. -/
public theorem image_or_small (b : 0 < B) (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (ball 0 1) →
      (∀ x ∈ ball (0:ℂ) 1, ‖f x‖ ≤ B) →
      ball (f 0) δ ⊆ f '' ball 0 1 ∨ ∀ w, ‖w‖ ≤ s → dist (f w) (f 0) < ε := by
  obtain ⟨δ,l,h⟩ := tiny_puncture (show 0 < 2*B+1 by positivity) p d (half_pos e)
  refine ⟨min δ (min 1 (ε/2)),by positivity,fun f a q ↦ ?_⟩
  refine or_iff_not_imp_left.mpr ?_
  intro z
  obtain ⟨y,m,v⟩ := Set.not_subset.mp z
  have g := mem_ball.mp m
  rw [lt_min_iff,lt_min_iff] at g
  have o : ‖y‖ < B+1 := by
    have r := norm_le_norm_sub_add y (f 0)
    rw [← dist_eq_norm] at r
    linarith only [r,g.2.1,q 0 (mem_ball_self one_pos)]
  have k := h (fun x ↦ f x-y) (fun x m ↦ (a x m).sub analyticAt_const)
    (fun x m ↦ sub_ne_zero.mpr fun j ↦ v ⟨x,m,j⟩)
    (fun x m ↦ (norm_sub_le _ _).trans_lt (by linarith only [o,q x m]))
    (by rw [← dist_eq_norm,dist_comm]; exact g.1)
  intro w t
  have j := k w t
  rw [← dist_eq_norm] at j
  linarith only [j,g.2.2,dist_triangle (f w) y (f 0)]

end
end MandelbrotArea.Periods.Surgery
