module

public import MandelbrotArea.BranchOrder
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
# Gluing the inverse branches beyond the unit circle

Any two overlapping continuation disks meet inside the unit disk.
First take a suitable point on the chord joining their centers, then
use openness and closure. Analytic uniqueness gives compatibility.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Arc

variable {U : ↑components} {b u : ℂ} {r s : ℝ} {F H : ℂ → ℂ}

public lemma chord (l : ‖b‖ = 1) (t : ‖u‖ = 1) (a : 0 < r) (v : 0 < s)
    (e : (ball b r ∩ ball u s).Nonempty) :
    ∃ z ∈ ball b r ∩ ball u s, z ∈ ball (0:ℂ) 1 := by
  obtain ⟨w,k,j⟩ := e
  have d : dist b u < r+s :=
    (dist_triangle b w u).trans_lt (add_lt_add (by rw [dist_comm]; exact k) j)
  let x := r/(r+s)
  have p : 0 < x := div_pos a (add_pos a v)
  have q : x < 1 := (div_lt_one (add_pos a v)).mpr (by linarith)
  have a0 : x*(r+s) = r := div_mul_cancel₀ _ (add_pos a v).ne'
  let z := AffineMap.lineMap b u x
  have c : z ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact (convex_closedBall _ _).lineMap_mem (mem_closedBall_zero_iff.mpr l.le)
      (mem_closedBall_zero_iff.mpr t.le) ⟨p.le,q.le⟩
  have m : z ∈ ball b r ∩ ball u s := by
    unfold z
    rw [mem_inter_iff,mem_ball,mem_ball,dist_lineMap_left,dist_lineMap_right,
      Real.norm_of_nonneg p.le,Real.norm_of_nonneg (sub_nonneg.mpr q.le)]
    exact ⟨(mul_lt_mul_of_pos_left d p).trans_eq a0,
      (mul_lt_mul_of_pos_left d (sub_pos.mpr q)).trans_eq (by linarith)⟩
  obtain ⟨y,hy,h⟩ := ((mem_closure_iff_frequently.mp c).and_eventually
    ((isOpen_ball.inter isOpen_ball).eventually_mem m)).exists
  exact ⟨y,h,hy⟩

public theorem compatible (l : Arc U b r F) (t : Arc U u s H) :
    EqOn F H (ball b r ∩ ball u s) := by
  intro w hw
  obtain ⟨z,m,x⟩ := chord l.unit t.unit l.pos t.pos ⟨w,hw⟩
  have v : F =ᶠ[𝓝 z] H := by
    filter_upwards [(isOpen_ball.inter isOpen_ball).eventually_mem m,
      isOpen_ball.eventually_mem x] with y hy ky
    exact (l.agrees ⟨hy.1,ky⟩).trans (t.agrees ⟨hy.2,ky⟩).symm
  exact (l.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (t.analytic.mono inter_subset_right) ((convex_ball _ _).inter
      (convex_ball _ _)).isPreconnected m v hw

private lemma at_point (U : ↑components) (z : ℂ) :
    ∃ w : ℂ, (z ∈ ball (0:ℂ) 1 → w = Dirichlet.g U z) ∧
      ∀ b r F, Arc U b r F → z ∈ ball b r → w = F z := by
  by_cases h : ∃ b r F, Arc U b r F ∧ z ∈ ball b r
  · obtain ⟨b,r,F,v,y⟩ := h
    exact ⟨F z,fun a ↦ v.agrees ⟨y,a⟩,fun _ _ _ u m ↦ v.compatible u ⟨y,m⟩⟩
  exact ⟨Dirichlet.g U z,fun _ ↦ rfl,fun b r F v y ↦ (h ⟨b,r,F,v,y⟩).elim⟩

public def extended (U : ↑components) (z : ℂ) := Classical.choose (at_point U z)

public lemma restrict (U : ↑components) : EqOn (extended U) (Dirichlet.g U) (ball 0 1) :=
  fun _ hz ↦ (Classical.choose_spec (at_point _ _)).1 hz

public lemma local_eq (h : Arc U b r F) : EqOn (extended U) F (ball b r) :=
  fun _ hz ↦ (Classical.choose_spec (at_point _ _)).2 b r F h hz

public lemma glued (h : Arc U b r F) : Arc U b r (extended U) := by
  refine ⟨h.unit,h.pos,h.le,?_,(restrict U).mono inter_subset_right,?_⟩
  · exact fun z hz ↦ (h.analytic z hz).congr
      ((isOpen_ball.eventually_mem hz).mono fun _ m ↦ (h.local_eq m).symm)
  · intro z hz
    rw [h.local_eq hz]
    exact h.equation z hz

end Arc

end
end MandelbrotArea.Periods
