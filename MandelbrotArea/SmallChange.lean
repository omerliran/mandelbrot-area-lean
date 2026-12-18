module

public import MandelbrotArea.ThetaCoverage
public import MandelbrotArea.DiskShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A holomorphic perturbation of the identity

A bound on the displacement gives both a zero and a two-sided
derivative estimate. We will use the same lemma twice, once in
the parameter coordinate and once in the dynamical coordinate.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


open scoped NNReal

public structure Small (r : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < r
  hol : AnalyticOnNhd ℂ f (ball 0 r)
  close : ∀ w ∈ ball 0 r, ‖w-f w‖ ≤ r/4

namespace Small

variable {r : ℝ} {f : ℂ → ℂ} {z : ℂ} (h : Small r f)
include h

public lemma inner (v : ‖z‖ ≤ r/3) : z ∈ ball (0:ℂ) r :=
  mem_ball_zero_iff.mpr (by linarith [h.pos])

public lemma bound (v : ‖z‖ ≤ r/3) : ‖deriv (id-f) z‖ ≤ 1/2 := by
  have s : closedBall z (r/2) ⊆ ball (0:ℂ) r :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith [h.pos])
  have p := half_pos h.pos
  have d : DiffContOnCl ℂ (id-f) (ball z (r/2)) := by
    refine ⟨(differentiableOn_id.sub h.hol.differentiableOn).mono
      (ball_subset_closedBall.trans s),?_⟩
    rw [closure_ball _ p.ne']
    exact (continuousOn_id.sub h.hol.continuousOn).mono s
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p d
    (fun x hx ↦ h.close _ (s (sphere_subset_closedBall hx)))).trans
      ((div_le_iff₀ p).mpr (by linarith))

public theorem slope (v : ‖z‖ ≤ r/3) :
    1/2 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ 3/2 := by
  have a := h.bound v
  rw [deriv_sub differentiableAt_id (h.hol z (h.inner v)).differentiableAt,deriv_id'] at a
  have b := norm_sub_norm_le (1:ℂ) (deriv f z)
  have d := norm_sub_norm_le (deriv f z) (1:ℂ)
  rw [norm_one] at b
  rw [norm_one,norm_sub_rev] at d
  constructor <;> linarith

public theorem zero : ∃ z : ℂ, ‖z‖ ≤ r/4 ∧ f z = 0 := by
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  let X := closedBall (0:ℂ) (r/3)
  have m : MapsTo (id-f) X X := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr ((h.close _ (h.inner (mem_closedBall_zero_iff.mp hx))).trans
      (by linarith [h.pos]))
  have b (x) (hx : x ∈ X) : ‖deriv (id-f) x‖ ≤ 1/2 := h.bound (mem_closedBall_zero_iff.mp hx)
  have ctr : ContractingWith K (m.restrict _ _ _) := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist ((id-f : ℂ → ℂ) (x:ℂ)) ((id-f : ℂ → ℂ) (y:ℂ)) ≤ (1/2:ℝ)*dist (x:ℂ) (y:ℂ)
    rw [dist_eq_norm,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu ↦ differentiableAt_id.sub
        (h.hol u (h.inner (mem_closedBall_zero_iff.mp hu))).differentiableAt)
      b (convex_closedBall _ _) y.2 x.2
  obtain ⟨x,hx,e,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    m ctr (mem_closedBall_self (by linarith [h.pos])) (edist_ne_top _ _)
  change x-f x = x at e
  exact ⟨_,e ▸ h.close x (h.inner (mem_closedBall_zero_iff.mp hx)),sub_eq_self.mp e⟩

end Small

end
end MandelbrotArea.Rigidity.Moving
