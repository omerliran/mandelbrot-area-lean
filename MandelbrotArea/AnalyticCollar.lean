module

public import MandelbrotArea.GlueArcs
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# A whole disk of continuation for every attracting component

For each component there is a positive width on which the inverse
multiplier extends analytically and has modulus at most six. The
width may depend on the component.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

public structure Collar (U : ↑components) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  analytic : AnalyticOnNhd ℂ (Arc.extended U) (closedBall 0 (1+r))
  equation : ∀ z ∈ closedBall (0:ℂ) (1+r), ∃ y : ℂ,
    cycleSystem (period U-1) (Arc.extended U z,y) = (0,z)

namespace Collar
open Arc
variable {U : ↑components} {b z : ℂ} {r : ℝ}

private def good (U : ↑components) (z : ℂ) :=
  AnalyticAt ℂ (extended U) z ∧
    ∃ y : ℂ, cycleSystem (period U-1) (extended U z,y) = (0,z)

private lemma near (U : ↑components) (h : z ∈ closedBall (0:ℂ) 1) :
    ∀ᶠ x in 𝓝 z, good U x := by
  rcases (mem_closedBall_zero_iff.mp h).eq_or_lt with j|j
  · obtain ⟨d,F,a⟩ := NeutralCycle.every_angle U j
    filter_upwards [ball_mem_nhds z a.pos] with x hx
    exact ⟨a.glued.analytic x hx,a.glued.equation x hx⟩
  let B := inverseBranch (central U)
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr j)] with x hx
  refine ⟨(B.analytic x hx).congr
    ((isOpen_ball.eventually_mem hx).mono fun _ v ↦ (restrict U v).symm),B.p x,?_⟩
  rw [restrict U hx]
  have e := B.equation x hx
  have u : index (central U) = period U-1 := by rw [index,central_spec]
  rw [← u]
  exact e

public theorem exists_width (U : ↑components) : ∃ r, Collar U r := by
  have m : closedBall (0:ℂ) 1 ⊆ interior {z | good U z} :=
    fun _ h ↦ mem_interior_iff_mem_nhds.mpr (near U h)
  obtain ⟨ε,v,t⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open isOpen_interior m
  rw [thickening_closedBall v zero_le_one] at t
  let r := min (ε/2) 1
  have e : 1+r < ε+1 := by linarith [show r ≤ ε/2 from min_le_left _ _]
  have a : closedBall (0:ℂ) (1+r) ⊆ {z | good U z} :=
    (closedBall_subset_ball e).trans (t.trans interior_subset)
  exact ⟨r,lt_min (half_pos v) zero_lt_one,min_le_right _ _,fun _ h ↦ (a h).1,fun _ h ↦ (a h).2⟩

public def width (U : ↑components) : ℝ := Classical.choose (exists_width U)

public theorem spec (U : ↑components) : Collar U (width U) :=
  Classical.choose_spec (exists_width U)

variable (h : Collar U r)
include h

public lemma arc (t : ‖b‖ = 1) : Arc U b r (extended U) := by
  have k : ball b r ⊆ closedBall 0 (1+r) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have e := norm_le_norm_sub_add z b
    rw [← dist_eq_norm,t] at e
    linarith [mem_ball.mp hz]
  exact ⟨t,h.pos,h.le,h.analytic.mono k,(restrict U).mono inter_subset_right,
    fun _ hz ↦ h.equation _ (k hz)⟩

public lemma bound (m : z ∈ closedBall (0:ℂ) (1+r)) : ‖extended U z‖ ≤ 6 := by
  obtain ⟨y,e⟩ := h.equation _ m
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  dsimp only at e
  refine Dirichlet.parameter_norm (z:=y) (Nat.succ_pos _) e.1 ?_
  rw [e.2]
  linarith [h.le,mem_closedBall_zero_iff.mp m]

end Collar

end
end MandelbrotArea.Periods
