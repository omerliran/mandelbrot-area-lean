module

public import MandelbrotArea.SurgeryClopen
import Mathlib.Analysis.Complex.OpenMapping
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
# Lifting an exact critical-value segment to a controlled return window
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


public lemma critical_open (n : ℕ) : IsOpenMap (critical n) := by
  have e : AnalyticOnNhd ℂ (critical n) univ := fun _ _ ↦ (critical_entire n).analyticAt _
  apply e.is_constant_or_isOpenMap.resolve_left
  rintro ⟨w,h⟩
  let z : ℂ := ((‖w‖+2 : ℝ) : ℂ)
  have y : ‖z‖ = ‖w‖+2 := Complex.norm_real _ |>.trans (Real.norm_of_nonneg (by positivity))
  have r := Visits.Sublevel.far (show 2 ≤ ‖z‖ by rw [y]; linarith [norm_nonneg w]) n
  rw [h z,y] at r
  linarith

public lemma closed_segment (x y : ℂ) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul
    continuous_const).add (continuous_id.smul continuous_const))).isClosed

public lemma inside (z : ℂ) : segment ℝ z 0 ⊆ closedBall 0 ‖z‖ :=
  (convex_closedBall _ _).segment_subset (by simp) (mem_closedBall_self (norm_nonneg z))

public structure Trace (c : ℂ) (q : ℕ) (S : Set ℂ) (m : ℕ) (E : Set ℂ) : Prop where
  compact : IsCompact E
  connected : IsPreconnected E
  start : c ∈ E
  past : ∀ i < m, ∀ x ∈ E, point x 0 (i*q) ∈ S
  final : ∀ x ∈ E, point x 0 (m*q) ∈ segment ℝ (point c 0 (m*q)) 0

public theorem follows (a : Perturb.Fixed c q U S η) (l : 0 < m*q)
    (b : closedBall 0 ‖point c 0 (m*q)‖ ⊆ U) (o : IsOpen K) (p : IsCompact (closure K))
    (h : c ∈ K) (w : closure K ⊆ ball c η) :
    ∃ E, Trace c q S m E ∧ E ⊆ closure K ∧
      ∃ x ∈ E, point x 0 (m*q) = 0 ∨ x ∈ frontier K := by
  let F := fun x : ℂ ↦ point x 0 (m*q)
  have y : Continuous F ∧ IsOpenMap F := by
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    have v : F = critical n := by funext z; unfold F point; rw [e,zero_start]
    rw [v]
    exact ⟨(critical_entire n).continuous,critical_open n⟩
  obtain ⟨E,t,s,k,j,v,d⟩ := lift o p h (closed_segment (F c) 0)
    (convex_segment _ _).isPreconnected (left_mem_segment _ _ _) (right_mem_segment _ _ _) y.1 y.2
  exact ⟨E,⟨t,s,k,fun _ i ↦ a.no_exit (m:=m) s k (j.trans w)
    (fun _ u ↦ b (inside _ (v u))) i,fun _ u ↦ v u⟩,j,d⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
