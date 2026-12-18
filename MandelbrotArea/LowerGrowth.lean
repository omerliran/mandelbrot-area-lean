module

public import MandelbrotArea.InverseLength
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import all MandelbrotArea.DiskShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The sharp lower growth theorem on the unit disk

The shortest segment reaching the frontier of the image of a
closed subdisk is contained in that image. Its inverse ends on
the circle of the chosen radius.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

open Periods.Renorm
variable {r s t : ℝ} {x u z : ℂ}
    {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f disk) (i : InjOn f disk)

include a i

public theorem round_image (hs : 0 ≤ s) (l : s < 1) :
    ball (f 0) (s/(1+s)^2 * ‖deriv f 0‖) ⊆ f '' closedBall 0 s := by
  let K := f '' closedBall 0 s
  have sub : closedBall (0:ℂ) s ⊆ disk := closedBall_subset_ball l
  have cp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (a.continuousOn.mono sub)
  have v : f 0 ∈ K := mem_image_of_mem f (mem_closedBall_self hs)
  obtain ⟨y,hy,e⟩ := cp.exists_mem_frontier_infDist_compl_eq_dist v
  obtain ⟨x,hx,rfl⟩ := cp.isClosed.frontier_subset hy
  have eq : dist x 0 = s := le_antisymm (mem_closedBall.mp hx)
    (not_lt.mp (fun m ↦ hy.2 (DiskShift.interior_of_inside a i
      (ball_subset_closedBall.trans sub) (mem_ball.mpr m))))
  let t := infDist (f 0) Kᶜ
  have m : closedBall (f 0) t ⊆ K := by
    by_cases u : t = 0
    · simpa [u]
    rw [← closure_ball _ u]
    exact closure_minimal ball_infDist_compl_subset cp.isClosed
  have b := segment_length a i (sub hx) (by
    rw [dist_comm,← e]
    exact m.trans (image_mono sub))
  rw [dist_zero_right] at eq
  rw [eq,dist_comm,← e] at b
  exact (ball_subset_ball b).trans ball_infDist_compl_subset

public theorem lower_growth (h : ‖z‖ < 1) :
    ‖z‖/(1+‖z‖)^2 * ‖deriv f 0‖ ≤ ‖f z - f 0‖ := by
  rcases (norm_nonneg z).eq_or_lt with l|l
  · rw [← l,zero_div,zero_mul]; exact norm_nonneg _
  have m : Tendsto (fun t : ℝ ↦ t/(1+t)^2 * ‖deriv f 0‖)
      (𝓝[<] ‖z‖) (𝓝 (‖z‖/(1+‖z‖)^2 * ‖deriv f 0‖)) :=
    (show ContinuousAt (fun t : ℝ ↦ t/(1+t)^2 * ‖deriv f 0‖) ‖z‖ by
      fun_prop (disch := positivity)).continuousWithinAt
  apply le_of_tendsto m
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds l)] with t ht p
  have u : t < ‖z‖ := ht
  by_contra! k
  obtain ⟨w,hw,ew⟩ := round_image a i (le_of_lt p) (u.trans h)
    (show f z ∈ _ from mem_ball.mpr (by rw [dist_eq_norm]; exact k))
  have j := i (closedBall_subset_ball (u.trans h) hw) (mem_ball_zero_iff.mpr h) ew
  exact u.not_ge (j ▸ mem_closedBall_zero_iff.mp hw)

public theorem sharp_image (hs : 0 ≤ s) (l : s < 1) :
    ball (f 0) (s/(1+s)^2 * ‖deriv f 0‖) ⊆ f '' ball 0 s := by
  intro w hw
  obtain ⟨x,hx,rfl⟩ := round_image a i hs l hw
  refine ⟨x,mem_ball_zero_iff.mpr ?_,rfl⟩
  rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with k|k
  · have e := lower_growth a i (k.trans_lt l)
    rw [k,← dist_eq_norm] at e
    exact (e.not_gt (mem_ball.mp hw)).elim
  exact k

end
end MandelbrotArea.Univalent
