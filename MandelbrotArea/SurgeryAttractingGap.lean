module

public import MandelbrotArea.SurgeryPassages
public import MandelbrotArea.AttractingOrbit
public import MandelbrotArea.PointwiseSplit
import Mathlib.Analysis.Complex.Schwarz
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
# Uniform obstruction to small terminal values in an attracting disk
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


public lemma orbit_gap (u : x ∈ attracting) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, ‖critical n x‖ < δ → critical n x = 0 := by
  by_cases b : x ∈ centers
  · obtain ⟨n,h⟩ := b
    have v : IsPeriodicPt (quad x) (n+1) (point x 0 0) := by
      change (quad x)^[n+1] 0 = 0
      rwa [zero_start]
    have e : Set.Finite (Set.range (point x 0)) := ReturnJet.finite_of_repeat v (Nat.succ_pos _)
    have t : IsOpen (Set.range (point x 0) \ {0})ᶜ := e.sdiff.isClosed.isOpen_compl
    obtain ⟨δ,d,y⟩ := Metric.isOpen_iff.mp t 0 (fun z ↦ z.2 (mem_singleton _))
    refine ⟨δ,d,fun i k ↦ ?_⟩
    by_contra m
    exact y (mem_ball_zero_iff.mpr k) ⟨⟨i+1,zero_start _ _⟩,m⟩
  have v : 0 ∉ CenterCount.tail x := fun m ↦ CenterCount.no_zero u b m rfl
  have t : IsOpen (CenterCount.tail x)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨δ,d,y⟩ := Metric.isOpen_iff.mp t 0 v
  exact ⟨δ,d,fun i k ↦ False.elim (y (mem_ball_zero_iff.mpr k) (subset_closure ⟨i,rfl⟩))⟩

public lemma orbit_lip (b : ball x r ⊆ MandelbrotArea.M)
    (m : y ∈ ball x r) (n : ℕ) :
    dist (critical n y) (critical n x) ≤ 4/r * dist y x := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (critical_entire n).differentiableOn _ m
  intro z k
  rw [mem_closedBall,dist_eq_norm]
  refine (norm_sub_le _ _).trans ?_
  have v := critical_bound (b (mem_ball_self (pos_of_mem_ball m))) n
  linarith [critical_bound (b k) n]

public theorem near_zero (u : x ∈ attracting) (b : ball x r ⊆ MandelbrotArea.M)
    (p : 0 < r) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ n,
      ‖critical n y‖ < δ → critical n x = 0 := by
  obtain ⟨δ,d,h⟩ := orbit_gap u
  have t : ContinuousAt (fun y ↦ 4/r * dist y x) x :=
    continuousAt_const.mul (continuousAt_id.dist continuousAt_const)
  refine ⟨δ/2,half_pos d,?_⟩
  filter_upwards [ball_mem_nhds x p,t.eventually (gt_mem_nhds
    (show 4/r * dist x x < δ/2 by rw [dist_self,mul_zero]; exact half_pos d))]
    with y m a n v
  apply h n
  have z := norm_le_norm_sub_add (critical n x) (critical n y)
  rw [← dist_eq_norm,dist_comm] at z
  linarith only [z,orbit_lip b m n,a,v]

end Terminal

end
end MandelbrotArea.Periods.Surgery
