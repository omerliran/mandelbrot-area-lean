module

public import MandelbrotArea.PlaneExteriorExtension
public import MandelbrotArea.DiskIndexStability
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

/-!
# Analyticity on the exterior and global conjugacy on a disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Outside
open Motion Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

public lemma Disk.reverse (h : Disk a R) (t : c ∈ ball a R)
    (k : Disk c r) (s : a ∈ ball c r) : LeftInverse (move c a) (move a c) := by
  have b : EqOn (move c a ∘ move a c) id (body a)ᶜ := by
    intro z m
    simp only [comp_apply,id,h.ray t m,k.ray s (h.outside t m),h.back t m]
  exact fun z ↦ b.closure ((k.continuous s).comp (h.continuous t))
    continuous_id (h.dense z)

public lemma Disk.homeo (h : Disk a R) (u : c ∈ ball a (R/2)) (l : Repelling c) :
    ∃ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = move a c := by
  have t : c ∈ ball a R := ball_subset_ball (half_le_self h.pos.le) u
  have s : a ∈ ball c (R/2) := mem_ball_comm.mp u
  have k : Disk c (R/2) := by
    refine disk (half_pos h.pos) (Subset.trans ?_ h.sub) l
    intro z v
    exact mem_ball.mpr ((dist_triangle z c a).trans_lt
      (by linarith [mem_ball.mp v,mem_ball.mp u]))
  exact ⟨⟨⟨_,_,h.reverse t k s,k.reverse s h t⟩,h.continuous t,k.continuous s⟩,rfl⟩

public lemma Disk.joined (h : Disk a R) (t : c ∈ ball a R)
    (e : (H : ℂ → ℂ) = move a c) : Joined H :=
  ⟨move a,a,R,a,c,mem_ball_self h.pos,t,h.analytic,fun _ ↦ h.injective,h.start,
    fun z ↦ congrFun e.symm z⟩

public lemma Disk.displacement (h : Disk a R) :
    ∃ B : ℝ, ∀ c ∈ ball a R, ∀ z, ‖move a c z - z‖ ≤ B := by
  obtain ⟨B,_,d⟩ := ray_uniform
  refine ⟨B,fun c t z ↦ ?_⟩
  have u : (body a)ᶜ ⊆ {x | ‖move a c x - x‖ ≤ B} := by
    intro x r
    change ‖move a c x - x‖ ≤ B
    rw [h.ray t r]
    exact d a h.center c (h.sub t) x r
  exact closure_minimal u (isClosed_le ((h.continuous t).sub continuous_id).norm
    continuous_const) (h.dense z)

public lemma Disk.conjugates (h : Disk a R) (t : c ∈ ball a R) :
    Semiconj (move a c) (quad a) (quad c) := by
  have d (b : ℂ) : Continuous (quad b) := (continuous_id.pow 2).add continuous_const
  have m : EqOn (move a c ∘ quad a) (quad c ∘ move a c) (body a)ᶜ := by
    intro z v
    have q : quad a z ∉ body a := by
      intro f
      exact v (Recurrence.Fatou.body_pull h.center f)
    rw [comp_apply,comp_apply,h.ray t q,h.ray t v,rayMotion_quad (h.small t v)]
  exact fun z ↦ m.closure ((h.continuous t).comp (d a))
    ((d c).comp (h.continuous t)) (h.dense z)

public lemma Disk.exterior (h : Disk a R) (t : c ∈ ball a R)
    (z : ℂ) (l : z ∉ body a) : DifferentiableAt ℂ (move a c) z := by
  have v := h.small t l
  rw [critical_height (h.sub t)] at v
  have k : 0 < ‖Julia.coord a z‖ ∧ ‖Julia.coord a z‖ < 1 := by
    rw [coord_norm]
    exact ⟨value_pos _ _,v⟩
  have d := (slice_analytic (h.sub t) _ k).comp (Backward.Tube.Slice.analytic h.center l)
  exact d.differentiableAt.congr_of_eventuallyEq
    (((body_compact h.center).isClosed.isOpen_compl.eventually_mem l).mono fun _ m ↦
      h.ray t m)

public lemma Disk.potential (h : Disk a R) (t : c ∈ ball a R) (z : ℂ) :
    value c (move a c z) = value a z := by
  have m : EqOn (value c ∘ move a c) (value a) (body a)ᶜ := by
    intro x b
    rw [comp_apply,h.ray t b,rayMotion_value (h.small t b)]
  exact m.closure ((value_cont c).comp (h.continuous t)) (value_cont a) (h.dense z)

public lemma Disk.body_iff (h : Disk a R) (t : c ∈ ball a R) (z : ℂ) :
    move a c z ∈ body c ↔ z ∈ body a := by
  rw [Julia.body_iff (h.sub t),h.potential t,Julia.body_iff h.center]

public lemma little_subset (p : 0 < n) (s : c ∈ M)
    (m : QuadraticLike ((quad c)^[n]) U V) :
    filled ((quad c)^[n]) U ⊆ body c := by
  obtain ⟨B,b⟩ := orbit_bound (c:=c) p m.relatively_compact
  exact fun z r ↦ Tip.bounded_of s (b z (fun i ↦ subset_closure (r i)))

end Outside
end
end MandelbrotArea.Periods.Parapuzzle
