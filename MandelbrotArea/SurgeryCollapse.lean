module

public import MandelbrotArea.SurgeryUnsquare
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
# Uniform continuity of the entire critical orbit on derivative tail disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

public theorem late (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (N : ℕ) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), diskAt f c n B →
      MapsTo f (ball 0 1) (ball c η) → ∀ j ≤ n, n ≤ j+N →
      ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε := by
  induction N generalizing ε with
  | zero =>
    obtain ⟨η,q,h⟩ := terminal u b p d e
    refine ⟨η,q,fun n f t r j z l ↦ ?_⟩
    obtain rfl : j = n := by omega
    exact h _ _ t r
  | succ N ih =>
    have v : 0 < (ε/4)^2/2 := by positivity
    obtain ⟨η,q,h⟩ := ih v
    obtain ⟨δ,m,g⟩ := terminal u b p d e
    refine ⟨min δ (min η ((ε/4)^2/2)),lt_min m (lt_min q v),fun n f t r j z l w x ↦ ?_⟩
    rcases z.eq_or_lt with a|a
    · subst j
      exact g _ _ t (r.mono_right (ball_subset_ball (min_le_left _ _))) w x
    have r' := r.mono_right (ball_subset_ball (min_le_right _ _))
    exact unsquare_phase t p d e (r'.mono_right (ball_subset_ball (min_le_right _ _)))
      (h n f t (r'.mono_right (ball_subset_ball (min_le_left _ _))) (j+1) a (by omega)) x

/-- For every fixed bound on all derivative tails, the critical orbits
vary uniformly little on compact subdisks of sufficiently small disks.
There is no dependence on the number of iterates. -/
public theorem phases_small (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), diskAt f c n B →
      MapsTo f (ball 0 1) (ball c η) → ∀ j ≤ n,
      ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε := by
  obtain ⟨η,N,q,h⟩ := early u b p d e
  obtain ⟨δ,v,y⟩ := late u b p d N e
  refine ⟨min η δ,lt_min q v,fun n f t r j m ↦ ?_⟩
  rcases lt_or_ge (j+N) n with k|k
  · exact h _ _ t (r.mono_right (ball_subset_ball (min_le_left _ _))) j k
  exact y _ _ t (r.mono_right (ball_subset_ball (min_le_right _ _))) j m k

end
end MandelbrotArea.Periods.Surgery
