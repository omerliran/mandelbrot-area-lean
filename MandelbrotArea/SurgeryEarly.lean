module

public import MandelbrotArea.SurgeryNearEscape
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
# Uniform collapse of all but a bounded number of final phases
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

/-- The early parts of all critical orbits change by arbitrarily little
when one moves on a small disk with a common bound for derivative tails.
The number of excluded phases depends only on the base data. -/
public theorem early (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), diskAt f c n B →
      MapsTo f (ball 0 1) (ball c η) → ∀ j, j+N < n →
      ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε := by
  obtain ⟨δ,v,o⟩ := image_or_small (show 0 < B+2 by positivity) p d e
  obtain ⟨η,N,t,k⟩ := uniform_targets u.exceptional_mem.1 v (B+2)
  refine ⟨η,N,t,fun n f h y j r ↦ ?_⟩
  have l := o (fun z ↦ critical j (f z))
    (fun z m ↦ ((critical_entire j).analyticAt _).comp (h.analytic z m))
    (fun z m ↦ h.phases b (by omega : j < n) (mem_ball_zero_iff.mp m))
  simp only [h.2.2.1] at l
  refine l.resolve_left ?_
  intro q
  obtain ⟨x,a,i,hi,g⟩ := k _ (Visits.orbit_frontier u j)
  obtain ⟨z,m,rfl⟩ := q a
  have r₀ := g _ (y m)
  rw [point_critical] at r₀
  exact r₀.not_ge (h.phases b (by omega) (mem_ball_zero_iff.mp m))

end
end MandelbrotArea.Periods.Surgery
