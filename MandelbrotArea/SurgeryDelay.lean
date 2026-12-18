module

public import MandelbrotArea.SurgeryEscapeLift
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
# A bounded derivative near an infinitely renormalizable parameter delays escape
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Slope

public lemma orbit_grows (k : ‖x‖ ≤ 3) (e : 4 ≤ ‖point x z i‖)
    (l : i ≤ j) : ‖point x z i‖ ≤ ‖point x z j‖ := by
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ j l ih =>
    have q := norm_sub_norm_le ((point x z j)^2) (-x)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at q
    rw [point_step,quad]
    nlinarith only [q,ih,k,e]

public lemma round (m : ‖x‖ ≤ 3) (b : 1 ≤ B) (l : 0 < n)
    (d : ‖dyn x n‖ ≤ B) (h : 6 ≤ ‖critical n x‖) (k : dist z x < 2*(1/(4*B))) :
    ‖point x z n‖ < 40*B := by
  obtain ⟨g,t,v,u⟩ := far_lift x h
  have i : 2*(1/(4*B)) < ‖deriv g 0‖/4 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [u,h,mul_le_mul_of_nonneg_left d (norm_nonneg (deriv g 0))]
  have j := far_point t v (k.trans i)
  rw [dist_eq_norm] at j
  have r := mul_le_mul (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 8))
    d (norm_nonneg _) (by norm_num)
  linarith only [j,norm_le_norm_sub_add (point x z n) (critical n x),far_value l h,r,b]

/-- The derivative bound here is only on D_n itself. No derivative at
another time or another parameter is required. -/
public theorem nearby (u : InfiniteReturns c) (b : 1 ≤ B) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ x ∈ ball c η, ∀ n ≥ N, ‖dyn x n‖ ≤ B →
      ‖critical n x‖ < 6 := by
  let r := 1/(4*B)
  have p : 0 < r := by unfold r; positivity
  obtain ⟨z,k,y⟩ := Recurrence.escape_near (value_boundary u) p
  obtain ⟨δ,j,q,h⟩ := target_escape u.exceptional_mem.1 z y (40*B)
  refine ⟨min δ (min 1 r),max 1 j,by positivity,fun x m n l d ↦ ?_⟩
  have a : ‖x‖ ≤ 3 := by
    have e := critical_bound u.exceptional_mem.1 0
    change ‖c‖ ≤ 2 at e
    have v := norm_le_norm_sub_add x c
    rw [← dist_eq_norm] at v
    linarith only [v,e,(lt_min_iff.mp (lt_min_iff.mp (mem_ball.mp m)).2).1]
  have v := h _ (ball_subset_ball (min_le_left _ _) m)
  have g : 40*B < ‖point x z n‖ := v.trans_le (orbit_grows a (by linarith)
    ((le_max_right _ _).trans l))
  by_contra! e
  apply g.asymm
  apply round a b ((le_max_left _ _).trans l) d e
  change dist z x < 2*r
  linarith only [(lt_min_iff.mp (lt_min_iff.mp (mem_ball.mp m)).2).2,mem_ball.mp k,
    dist_triangle_right z x c]

end Slope

end
end MandelbrotArea.Periods.Surgery
