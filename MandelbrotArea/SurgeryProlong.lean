module

public import MandelbrotArea.SurgeryDelay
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
# Uniformly many additional iterates remain bounded at every scalar derivative record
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

public lemma earlier (h : ‖critical n x‖ < 6) (l : i ≤ n) :
    ‖critical i x‖ < 6 := by
  by_contra! y
  have v : ‖x‖ ≤ ‖critical i x‖ := by
    rcases le_total ‖x‖ 2 with p|p
    · linarith
    exact Visits.Sublevel.far p i
  exact h.not_ge (y.trans (grows v (by linarith) l))

public theorem prolong (u : InfiniteReturns c) (b : 1 ≤ B) (k : ℕ) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ x ∈ ball c η, ∀ n ≥ N, ‖dyn x n‖ ≤ B →
      ‖critical (n+k) x‖ < 6 := by
  induction k generalizing B with
  | zero => exact nearby u b
  | succ k ih =>
    obtain ⟨δ,N,p,r⟩ := nearby u b
    obtain ⟨ε,M,t,g⟩ := ih (show 1 ≤ 12*B by linarith)
    refine ⟨min δ ε,max N M,lt_min p t,fun x y n l d ↦ ?_⟩
    have a := r x (ball_subset_ball (min_le_left _ _) y) n ((le_max_left _ _).trans l) d
    rw [show n+(k+1)=n+1+k by omega]
    apply g x (ball_subset_ball (min_le_right _ _) y) _ (by omega)
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    exact mul_le_mul (by linarith) d (norm_nonneg _) (by norm_num)

/-- At a parameter sufficiently close to c, a bound on just D_n
guarantees K further bounded iterates, uniformly for every n. -/
public theorem all (u : InfiniteReturns c) (b : 1 ≤ B) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ ball c η, ∀ n, ‖dyn x n‖ ≤ B →
      ∀ j ≤ n+K, ‖critical j x‖ < 6 := by
  obtain ⟨δ,N,p,r⟩ := prolong u b K
  obtain ⟨ε,t,g⟩ := Metric.mem_nhds_iff.mp
    ((critical_entire (N+K)).continuous.continuousAt.norm.eventually
      (gt_mem_nhds ((critical_bound u.exceptional_mem.1 (N+K)).trans_lt (by norm_num : (2:ℝ) < 6))))
  refine ⟨min δ ε,lt_min p t,fun x v n d j l ↦ ?_⟩
  rcases le_total N n with m|m
  · exact earlier (r x (ball_subset_ball (min_le_left _ _) v) n m d) l
  exact earlier (g (ball_subset_ball (min_le_right _ _) v)) (by omega)

end Slope

end
end MandelbrotArea.Periods.Surgery
