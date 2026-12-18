module

public import MandelbrotArea.SurgeryApproachPeriod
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
# Infinitely renormalizable parameters avoid each fixed closed multiplier disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

open Crowd

public theorem avoid (u : InfiniteReturns c) (G : ↑components) :
    c ∉ Arc.extended G '' closedBall (0:ℂ) 1 := by
  rintro ⟨z,m,rfl⟩
  have t := Collar.spec G
  obtain ⟨y,e⟩ := t.equation z (closedBall_subset_closedBall
    (le_add_of_nonneg_right t.pos.le) m)
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  dsimp only at e
  have a := Envelope.all_repelling u (Nat.succ_pos (period G-1))
    ((state _ y _).1.symm.trans e.1)
  rw [mulAt,e.2] at a
  exact a.not_ge (mem_closedBall_zero_iff.mp m)

public theorem separation (u : InfiniteReturns c) (G : ↑components) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ < 1 → ε ≤ dist (Dirichlet.g G z) c := by
  have a : AnalyticOnNhd ℂ (Arc.extended G) (closedBall 0 1) := fun _ m ↦ on_chart m
  have k := ((isCompact_closedBall _ _).image_of_continuousOn a.continuousOn).isClosed
  obtain ⟨ε,p,h⟩ := Metric.mem_nhds_iff.mp (k.isOpen_compl.mem_nhds (avoid u G))
  refine ⟨ε,p,fun z v ↦ le_of_not_gt (fun q ↦ h (mem_ball.mpr q) ?_)⟩
  exact ⟨z,ball_subset_closedBall (mem_ball_zero_iff.mpr v),
    Arc.restrict G (mem_ball_zero_iff.mpr v)⟩

public theorem Passage.separation (w : Passage c n d L B G)
    (h : ∀ z : ℂ, ‖z‖ < 1 → ε ≤ dist (Dirichlet.g G z) c) :
    ε ≤ L*d := by
  obtain ⟨z,v,m,_⟩ := w.hit
  exact (h z v).trans m

end Approach

end
end MandelbrotArea.Periods.Surgery
