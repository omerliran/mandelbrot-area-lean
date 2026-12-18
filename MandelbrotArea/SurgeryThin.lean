module

public import MandelbrotArea.SurgeryAttractingGap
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
# Relative control near a putative non-covered parameter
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


public lemma cost_near (h : ¬Ample c) (u : c ∉ attracting) (p : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V : ↑components, (central V).val ∈ closedBall c δ →
      A < dist c (central V).val * jac V := by
  let F := {V : ↑components | score c V ≤ A^2}
  have t : Set.Finite F := Classical.byContradiction fun s ↦ h
    (Visits.infinite_scores (sq_pos_of_pos p) s)
  let Z := (fun V ↦ (central V).val) '' F
  have k : c ∉ Z := by
    rintro ⟨V,_,rfl⟩
    exact (Visits.center_dist_pos u V).ne' (dist_self _)
  have o : IsOpen Zᶜ := (t.image _).isClosed.isOpen_compl
  obtain ⟨d,e,w⟩ := Metric.isOpen_iff.mp o c k
  refine ⟨d/2,half_pos e,fun V m ↦ ?_⟩
  by_contra! y
  exact w (closedBall_subset_ball (half_lt_self e) m)
    ⟨V,pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) y 2,rfl⟩

public lemma half_inclusion (l : 0 < L) (v : 0 < dist c x) :
    ∀ᶠ y in 𝓝 x,
      ball y (dist c y/(2*L)) ⊆ ball x (dist c x/L) ∧
      ball x (dist c x/(2*L)) ⊆ ball y (dist c y/L) := by
  have p : dist c x/(2*L) + dist x x < dist c x/L := by
    rw [dist_self,add_zero]
    exact div_lt_div_of_pos_left v l (by linarith)
  let s := {y : ℂ | dist c y/(2*L) + dist y x < dist c x/L ∧
    dist c x/(2*L) + dist x y < dist c y/L}
  have o : IsOpen s := (isOpen_lt
    (((continuous_const.dist continuous_id).div_const _).add
      (continuous_id.dist continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_const.add (continuous_const.dist continuous_id))
      ((continuous_const.dist continuous_id).div_const _))
  filter_upwards [o.mem_nhds (show x ∈ s from ⟨p,p⟩)] with y m
  exact ⟨ball_subset_ball' m.1.le,ball_subset_ball' m.2.le⟩

public lemma hidden (h : ball x r ⊆ MandelbrotArea.M) (p : 0 < r) (u : x ∉ attracting) :
    ball x r ⊆ interior exceptional := by
  rcases ReturnRatio.alternative h with ⟨b,t⟩|t
  · exfalso
    refine u ?_
    rw [← components_cover]
    exact mem_iUnion.mpr ⟨_,t (mem_ball_self p)⟩
  exact t

end Terminal

end
end MandelbrotArea.Periods.Surgery
