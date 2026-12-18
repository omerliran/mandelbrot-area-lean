module

public import MandelbrotArea.LogWindow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# A minimum principle with a continuous cutoff
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)
open Periods.Renorm

/-- If every low point is strictly inside both constraints, the lower
bound holds everywhere in the intersection. -/
public theorem cutoff_minimum {D : ℂ → ℝ}
    (s : AnalyticOnNhd ℂ f (closedBall a R)) (q : ContinuousOn D (closedBall a R))
    (v : ∀ z ∈ closedBall a R, f z ≠ 0)
    (u : ∀ z ∈ closedBall a R, D z ≤ M → B * ‖f z‖ < 1 →
      z ∈ ball a R ∧ D z < M)
    (m : y ∈ closedBall a R) (l : D y ≤ M) : 1 ≤ B * ‖f y‖ := by
  let K := {z ∈ closedBall a R | D z ≤ M}
  have b : K ⊆ closedBall a R := fun _ k ↦ k.1
  have k : IsClosed K := isClosed_closedBall.isClosed_le q continuousOn_const
  have w : DiffContOnCl ℂ (fun z ↦ (f z)⁻¹) K := by
    apply DifferentiableOn.diffContOnCl
    rw [k.closure_eq]
    intro z t
    exact ((s _ (b t)).inv (v _ (b t))).differentiableAt.differentiableWithinAt
  rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (v _ m)),← norm_inv]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall.subset b) w _
    (subset_closure (show y ∈ K from ⟨m,l⟩))
  intro z t
  have i : z ∈ K := k.frontier_subset t
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (v _ i.1))]
  by_contra! h
  obtain ⟨d,e⟩ := u z i.1 i.2 h
  have o := isOpen_ball.mem_nhds d
  have p : closedBall a R ∈ 𝓝 z := mem_of_superset o ball_subset_closedBall
  apply t.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [p,(q.continuousAt p).eventually_lt continuousAt_const e] with x hx g
  exact ⟨hx,g.le⟩

end
end MandelbrotArea.LevelLog
