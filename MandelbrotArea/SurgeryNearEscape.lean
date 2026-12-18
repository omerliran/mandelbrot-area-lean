module

public import MandelbrotArea.SurgeryOmitted
public import MandelbrotArea.CriticalCloseness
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
# Uniformly escaping targets near every point of the Julia set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Julia

public lemma target_escape (h : c ∈ MandelbrotArea.M) (x : ℂ) (y : x ∉ body c) (B : ℝ) :
    ∃ (η : ℝ) (k : ℕ), 0 < η ∧ ∀ t ∈ ball c η, B < ‖point t x k‖ := by
  have v : ∃ k, B < ‖point c x k‖ := by
    by_contra! p
    exact y (Tip.bounded_of h p)
  obtain ⟨k,d⟩ := v
  have a : Continuous (fun t ↦ ‖point t x k‖) :=
    ((Expansion.point_continuous k).comp (continuous_id.prodMk continuous_const)).norm
  obtain ⟨η,p,u⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const a) c
    (show B < ‖point c x k‖ from d)
  exact ⟨η,k,p,fun _ m ↦ u m⟩

/-- The targets live in the dynamic plane. The same distance and time
bounds apply to every point of the Julia set and every nearby parameter. -/
public theorem uniform_targets (h : c ∈ MandelbrotArea.M) (p : 0 < ε) (B : ℝ) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ y ∈ frontier (body c),
      ∃ x ∈ ball y ε, ∃ k ≤ N, ∀ t ∈ ball c η, B < ‖point t x k‖ := by
  have k := (body_compact h).of_isClosed_subset isClosed_frontier
    (body_compact h).isClosed.frontier_subset
  apply k.induction_on (p:=fun S ↦ ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ y ∈ S,
    ∃ x ∈ ball y ε, ∃ k ≤ N, ∀ t ∈ ball c η, B < ‖point t x k‖)
  · exact ⟨1,0,one_pos,fun _ j ↦ j.elim⟩
  · rintro _ _ s ⟨η,N,q,u⟩
    exact ⟨η,N,q,fun _ d ↦ u _ (s d)⟩
  · rintro _ _ ⟨η,N,q,u⟩ ⟨δ,M,r,v⟩
    refine ⟨min η δ,max N M,lt_min q r,fun y b ↦ ?_⟩
    rcases b with a|a
    · obtain ⟨x,m,k,l,e⟩ := u y a
      exact ⟨x,m,k,l.trans (le_max_left _ _),
        fun _ j ↦ e _ (ball_subset_ball (min_le_left _ _) j)⟩
    obtain ⟨x,m,k,l,e⟩ := v y a
    exact ⟨x,m,k,l.trans (le_max_right _ _),
      fun _ j ↦ e _ (ball_subset_ball (min_le_right _ _) j)⟩
  intro y a
  obtain ⟨x,m,l⟩ := Recurrence.escape_near a (half_pos p)
  obtain ⟨η,k,u,v⟩ := target_escape h x l B
  refine ⟨ball y (ε/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos p)),
    η,k,u,fun z r ↦ ⟨x,mem_ball.mpr ?_,k,le_rfl,v⟩⟩
  linarith only [dist_triangle_right x z y,mem_ball.mp m,mem_ball.mp r]

public lemma point_critical (x : ℂ) (i k : ℕ) :
    point x (critical i x) k = critical (k+i) x := by
  rw [point,critical_eq,critical_eq,iterate_add_apply]

end
end MandelbrotArea.Periods.Surgery
