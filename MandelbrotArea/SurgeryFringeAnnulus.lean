module

public import MandelbrotArea.SurgeryFringeStretch
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Polynomial comparison on an annulus by maximum modulus
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Fringe

open Visits Crowd Approach NeutralCycle
open scoped Classical ComplexConjugate
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

public lemma annulus (p : 0 < r) (b : 0 < R)
    (a : ∀ x : ℂ, r ≤ ‖x‖ → ‖x‖ ≤ R → AnalyticAt ℂ f x)
    (v : ∀ x : ℂ, ‖x‖ = r → ‖f x‖ ≤ B)
    (t : ∀ x : ℂ, ‖x‖ = R → ‖f x‖ ≤ B)
    (l : r ≤ ‖w‖) (u : ‖w‖ ≤ R) : ‖f w‖ ≤ B := by
  let E := closedBall (0:ℂ) R ∩ (ball (0:ℂ) r)ᶜ
  have h : IsClosed E := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have d : Bornology.IsBounded E := isBounded_closedBall.subset inter_subset_left
  have q : AnalyticOnNhd ℂ f (closure E) := by
    rw [h.closure_eq]
    intro x e
    exact a x (le_of_not_gt (fun y ↦ e.2 (mem_ball_zero_iff.mpr y)))
      (mem_closedBall_zero_iff.mp e.1)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le d q.differentiableOn.diffContOnCl
  · intro z m
    rcases frontier_inter_subset _ _ m with j|j
    · have y := j.1
      rw [frontier_closedBall _ b.ne'] at y
      exact t z (mem_sphere_zero_iff_norm.mp y)
    have y := j.2
    rw [frontier_compl,frontier_ball _ p.ne'] at y
    exact v z (mem_sphere_zero_iff_norm.mp y)
  exact subset_closure ⟨mem_closedBall_zero_iff.mpr u,
    fun j ↦ l.not_gt (mem_ball_zero_iff.mp j)⟩

public theorem power (p : 0 < r) (b : 0 < R)
    (a : ∀ x : ℂ, r ≤ ‖x‖ → ‖x‖ ≤ R → AnalyticAt ℂ f x)
    (v : ∀ x : ℂ, ‖x‖ = r → ‖f x‖ ≤ B*r^n)
    (t : ∀ x : ℂ, ‖x‖ = R → ‖f x‖ ≤ B*R^n)
    (l : r ≤ ‖w‖) (u : ‖w‖ ≤ R) : ‖f w‖ ≤ B*‖w‖^n := by
  have h (x : ℂ) (e : 0 < ‖x‖) :
      ‖f x / x^n‖ ≤ B ↔ ‖f x‖ ≤ B * ‖x‖^n := by
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos e _)]
  rw [← h w (p.trans_le l)]
  apply annulus (f:=fun z ↦ f z / z^n) p b _ _ _ l u
  · exact fun x y z ↦ (a x y z).fun_div (analyticAt_id.fun_pow n)
      (pow_ne_zero _ (norm_pos_iff.mp (p.trans_le y)))
  · intro x e
    rw [h x (e.symm ▸ p),e]
    exact v x e
  intro x e
  rw [h x (e.symm ▸ b),e]
  exact t x e

end Fringe

end
end MandelbrotArea.Periods.Surgery
