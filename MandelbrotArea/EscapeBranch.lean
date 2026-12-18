module

public import MandelbrotArea.SquareRootStep
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuation along the local escaping component

A component of a strict superlevel set cannot have compact
closure inside the disk, by the maximum principle. This supplies
an endpoint of comparable distance even in a very thin region.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

variable {u v : ℂ} {R : ℝ} {S : Set ℂ}

public theorem traverse (a : Inside c x) (k : IsPreconnected S)
    (s : S ⊆ ball p R) (e : ∀ w ∈ S, Esc c w) (m : p ∈ S) (l : u ∈ S) :
    Lift x p R u := by
  have near (z) (hz : z ∈ S) : ∀ᶠ y in 𝓝[S] z,
      (Lift x p R z → Lift x p R y) ∧ (Lift x p R y → Lift x p R z) := by
    obtain ⟨δ,d,t⟩ := a.far (e _ hz)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds z (show 0 < δ/5 by positivity))] with y hy j
    have b := mem_ball.mp j
    rw [dist_eq_norm] at b
    constructor
    · apply Lift.step a (e p m) (e _ hz) (s hy)
      intro i
      rw [norm_sub_rev z,norm_sub_rev (x i)]
      linarith [t i]
    · apply Lift.step a (e p m) (e _ hy) (s hz)
      intro i
      rw [norm_sub_rev (x i)]
      have r := norm_sub_le_norm_sub_add_norm_sub z y (x i)
      rw [norm_sub_rev z y] at r
      linarith [t i]
  refine k.induction₂' (fun z y ↦ Lift x p R z → Lift x p R y) near
    (fun _ _ _ _ _ _ l v ↦ v ∘ l) m l ?_
  refine ⟨_,Good.const x 1,fun i ↦ ?_⟩
  have b := sub_ne_zero.mpr (sub_ne_zero.mp (a.ne (e _ m) i)).symm
  simp [b]

public theorem reaches (h : 0 < R) {F : ℂ → ℂ} (d : Differentiable ℂ F)
    (v : 3 < ‖F p‖) :
    ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ ball p R ∧ (∀ z ∈ S, 3 < ‖F z‖) ∧
      p ∈ S ∧ ∃ u ∈ S, R/2 ≤ ‖u-p‖ := by
  let D := ball p R ∩ {z | 3 < ‖F z‖}
  let U := connectedComponentIn D p
  have o : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const d.continuous.norm)
  have y : p ∈ D := ⟨mem_ball_self h,v⟩
  have a : p ∈ U := mem_connectedComponentIn y
  have b : U ⊆ D := connectedComponentIn_subset _ _
  refine ⟨U,isPreconnected_connectedComponentIn,fun _ hz ↦ (b hz).1,
    fun _ hz ↦ (b hz).2,a,?_⟩
  by_contra! j
  have u : closure U ⊆ closedBall p (R/2) :=
    closure_minimal (fun z hz ↦ mem_closedBall.mpr (by rw [dist_eq_norm]; exact (j z hz).le))
      isClosed_closedBall
  obtain ⟨z,hz,g⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall.subset (subset_closure.trans u)) ⟨p,a⟩ d.diffContOnCl
  have w : z ∈ D :=
    ⟨closedBall_subset_ball (by linarith : R/2 < R) (u hz.1),
      v.trans_le (g (subset_closure a))⟩
  have m : connectedComponentIn D z ∈ 𝓝 z := o.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn w)
  obtain ⟨t,ht,lt⟩ := mem_closure_iff_nhds.mp hz.1 _ m
  apply hz.2
  rw [(show IsOpen U from o.connectedComponentIn).interior_eq]
  change z ∈ connectedComponentIn D p
  rw [connectedComponentIn_eq lt,← connectedComponentIn_eq ht]
  exact mem_connectedComponentIn w

public theorem endpoint (a : c ∈ M) (x0 : Inside c x) (h : 0 < R) (l : Esc c p) :
    ∃ u ∈ ball p R, R/2 ≤ ‖u-p‖ ∧ Lift x p R u := by
  obtain ⟨n,j⟩ := ((l.large a).eventually (eventually_gt_atTop 3)).exists
  have d : Differentiable ℂ ((quad c)^[n]) :=
    (show Differentiable ℂ (quad c) from fun z ↦ (quad_deriv _ z).differentiableAt).iterate n
  obtain ⟨S,k,s,m,y,u,t,b⟩ := reaches h d j
  exact ⟨u,s t,b,traverse x0 k s (fun z hz ↦ ⟨n,(m z hz).le⟩) y t⟩

end
end MandelbrotArea.Periods.SummableOrbit
