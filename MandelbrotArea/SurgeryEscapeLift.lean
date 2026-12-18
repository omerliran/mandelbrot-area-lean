module

public import MandelbrotArea.SurgeryUniform
public import MandelbrotArea.DerivativeRegion
import Ray.Koebe.Koebe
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
# Escape forces a large derivative or a round dynamic disk of delayed escape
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

open Visits

public lemma dominated (x : ℂ) (h : 6 ≤ ‖critical n x‖) (l : i < n) :
    2 * ‖critical i x‖ ≤ ‖critical n x‖ := by
  rcases le_total ‖critical i x‖ 3 with k|k
  · linarith
  have v : ‖x‖ ≤ ‖critical i x‖ := by
    rcases le_total ‖x‖ 2 with a|a
    · linarith
    exact Sublevel.far a i
  have w : 2 * ‖critical i x‖ ≤ ‖critical (i+1) x‖ := by
    have q := norm_sub_norm_le ((critical i x)^2) (-x)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at q
    rw [critical]
    nlinarith only [k,v,q]
  exact w.trans (grows (by linarith) (by linarith) l)

public lemma far_margin (x : ℂ) (h : 6 ≤ ‖critical n x‖) (l : i < n) :
    ‖critical n x‖/2 ≤ dist (critical i x) (critical n x) := by
  rw [dist_comm,dist_eq_norm]
  exact (by linarith only [dominated x h l] :
    ‖critical n x‖/2 ≤ ‖critical n x‖-‖critical i x‖).trans (norm_sub_norm_le _ _)

public lemma far_lift (x : ℂ) (h : 6 ≤ ‖critical n x‖) :
    ∃ g, Expansion.Pullback x (critical n x) n (‖critical n x‖/2) g ∧
      g 0 = x ∧ ‖deriv g 0‖ * ‖dyn x n‖ = ‖critical n x‖/2 := by
  obtain ⟨g,t,v⟩ := land (by linarith) (critical_eq n x).symm (fun _ l ↦ far_margin x h l)
  refine ⟨g,t,v,?_⟩
  have a := t.slope Charts.center_mem
  rw [v,mul_comm] at a
  exact a

public lemma far_point {g : ℂ → ℂ}
    (t : Expansion.Pullback x (critical n x) n (‖critical n x‖/2) g)
    (v : g 0 = x) (l : dist z x < ‖deriv g 0‖/4) :
    dist (point x z n) (critical n x) < ‖critical n x‖/2 := by
  have m : z ∈ ball (g 0) (‖deriv g 0‖/4) := by rwa [v,mem_ball]
  obtain ⟨w,u,rfl⟩ := koebe_quarter t.ana t.inj m
  rw [point,t.solves w u,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg t.pos.le]
  exact mul_lt_of_lt_one_right t.pos (mem_ball_zero_iff.mp u)

/-- An escaping endpoint controls the expansion on the critical orbit. -/
public theorem far_value (p : 0 < n) (h : 6 ≤ ‖critical n x‖) :
    ‖critical n x‖ ≤ 8*‖x‖ * ‖dyn x n‖ := by
  obtain ⟨g,t,v,d⟩ := far_lift x h
  have y : ‖deriv g 0‖/4 ≤ ‖x‖ := by
    by_contra! k
    have q := far_point t v (z:=0) (by rwa [dist_zero_left])
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [point,zero_start] at q
    exact q.not_ge (far_margin x h (Nat.lt_succ_self n))
  linarith only [d,mul_le_mul_of_nonneg_right y (norm_nonneg (dyn x n))]

end Slope

end
end MandelbrotArea.Periods.Surgery
