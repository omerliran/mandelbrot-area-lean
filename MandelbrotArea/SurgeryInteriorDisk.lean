module

public import MandelbrotArea.SurgeryAwayCompact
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
# Excluding nonshrinking terminal contacts outside exceptional interior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


/-- At almost every parameter outside the exceptional interior there
are no exceptional disks of bounded relative distance and small radius. -/
public lemma no_hidden (v : ThickAt (interior exceptional)ᶜ c) (p : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < dist c x → dist c x ≤ δ →
      ¬ball x (dist c x/(2*L)) ⊆ interior exceptional := by
  obtain ⟨k,h⟩ := exists_nat_gt (4*L)
  obtain ⟨r,d,t⟩ := v k
  refine ⟨r*(4*L),by positivity,fun x a b f ↦ ?_⟩
  have y : 0 < dist c x/(4*L) := div_pos a (by positivity)
  have e := (div_le_iff₀ (by positivity : 0 < 4*L)).mpr b
  have j : dist c x ≤ (k:ℝ)*(dist c x/(4*L)) := by
    have q := mul_le_mul_of_nonneg_right h.le y.le
    rwa [mul_div_cancel₀ _ (by positivity : 4*L ≠ 0)] at q
  obtain ⟨z,m,g⟩ := t _ y e x j
  exact m (f (mem_ball.mpr (g.trans_lt
    (div_lt_div_of_pos_left a (by positivity) (by linarith)))))

public theorem local_shrinking (u : c ∉ attracting) (f : ¬Ample c)
    (v : ThickAt (interior exceptional)ᶜ c) (l : 0 < L) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∃ σ : ℝ, 0 < σ ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ closedBall c δ, ‖point x 0 n‖ < σ →
        (∀ z ∈ ball x (dist c x/L), ‖dyn z n‖ ≤ B) → dist c x < ε := by
  obtain ⟨r,p,h⟩ := annulus u f l b
  obtain ⟨s,q,k⟩ := no_hidden v l
  refine ⟨min r s,lt_min p q,fun ε e ↦ ?_⟩
  obtain ⟨σ,d,t⟩ := h ε e
  refine ⟨σ,d,?_⟩
  filter_upwards [t] with n j x m y g
  rw [mem_closedBall,dist_comm] at m
  by_contra! w
  exact k _ (e.trans_le w) (le_min_iff.mp m).2 (j _
    ⟨mem_closedBall.mpr (by rw [dist_comm]; exact (le_min_iff.mp m).1),
      fun a ↦ w.not_gt (by rw [dist_comm]; exact mem_ball.mp a)⟩ y g)

end Terminal

end
end MandelbrotArea.Periods.Surgery
