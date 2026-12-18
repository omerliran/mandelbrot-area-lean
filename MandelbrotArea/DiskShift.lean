module

public import MandelbrotArea.OrbitCharts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Translating inside a univalent disk

A uniform derivative lower bound on a closed subdisk gives a disk
in the image with no loss in the constant. Follow the inverse to
the nearest frontier point. The argument uses compactness at that point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace DiskShift

variable {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f disk) (i : InjOn f disk)
    {z w : ℂ} {s t : ℝ}
include a i

private lemma interior_of_inside (sub : ball z s ⊆ disk) (h : w ∈ ball z s) :
    f w ∈ interior (f '' closedBall z s) := by
  obtain ⟨R,r,l⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds h)
  have q := koebe_quarter' (a.mono (l.trans sub)) (i.mono (l.trans sub))
  have n := norm_pos_iff.mpr (i.deriv_ne_zero isOpen_ball (sub h) (a _ (sub h)))
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _
    (show 0 < R*‖deriv f w‖/4 by positivity)) (q.trans (image_mono (l.trans ball_subset_closedBall))))

private lemma inverse_norm (h : w ∈ disk) :
    DifferentiableAt ℂ (invFunOn f disk) (f w) ∧
      ‖deriv (invFunOn f disk) (f w)‖ * ‖deriv f w‖ = 1 := by
  have o : IsOpen disk := isOpen_ball
  have b := (inverse_analytic o i h (a _ h)).differentiableAt
  have e : invFunOn f disk ∘ f =ᶠ[𝓝 w] id := by
    filter_upwards [o.eventually_mem h] with x hx
    exact i.leftInvOn_invFunOn hx
  have k := e.deriv_eq
  rw [deriv_comp _ b (a _ h).differentiableAt,deriv_id'] at k
  exact ⟨b,by rw [← norm_mul,k,norm_one]⟩

public theorem inner_ball (sub : closedBall z s ⊆ disk) (hs : 0 ≤ s) (p : 0 < t)
    (low : ∀ x ∈ closedBall z s, t ≤ ‖deriv f x‖) :
    ball (f z) (s*t) ⊆ f '' closedBall z s := by
  let K := f '' closedBall z s
  have cp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (a.continuousOn.mono sub)
  have hz := mem_closedBall_self (x := z) hs
  have v : f z ∈ K := mem_image_of_mem f hz
  obtain ⟨y,hy,e⟩ := cp.exists_mem_frontier_infDist_compl_eq_dist v
  have l : y ∈ K := cp.isClosed.frontier_subset hy
  obtain ⟨x,hx,rfl⟩ := l
  have eq : dist x z = s := le_antisymm (mem_closedBall.mp hx)
    (not_lt.mp (fun m ↦ hy.2 (interior_of_inside a i
      (ball_subset_closedBall.trans sub) (mem_ball.mpr m))))
  let r := infDist (f z) Kᶜ
  have m : closedBall (f z) r ⊆ K := by
    by_cases u : r = 0
    · simpa [u]
    rw [← closure_ball _ u]
    exact closure_minimal ball_infDist_compl_subset cp.isClosed
  let g := invFunOn f disk
  have j (b : ℂ) (hb : b ∈ closedBall (f z) r) :
      DifferentiableAt ℂ g b ∧ ‖deriv g b‖ ≤ 1/t := by
    obtain ⟨u,hu,rfl⟩ := m hb
    obtain ⟨j,k⟩ := inverse_norm a i (sub hu)
    exact ⟨j,(le_div_iff₀ p).mpr ((mul_le_mul_of_nonneg_left (low u hu)
      (norm_nonneg _)).trans_eq k)⟩
  have d := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u h ↦ (j u h).1) (fun u h ↦ (j u h).2) (convex_closedBall _ _)
    (mem_closedBall_self infDist_nonneg)
    (show f x ∈ closedBall (f z) r by rw [mem_closedBall,dist_comm]; exact e.ge)
  rw [show g (f z) = z from i.leftInvOn_invFunOn (sub hz),
    show g (f x) = x from i.leftInvOn_invFunOn (sub hx),
    ← dist_eq_norm,eq,← dist_eq_norm,dist_comm,← e,div_mul_eq_mul_div,one_mul] at d
  exact (ball_subset_ball ((le_div_iff₀ p).mp d)).trans ball_infDist_compl_subset

end DiskShift

public theorem chart_shift_dist {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f disk)
    (i : InjOn f disk) {z h : ℂ} {s : ℝ} (p : 0 ≤ s) (l : ‖z‖ + s ≤ 1/4)
    (small : 3*‖h‖ < s*‖deriv f 0‖) :
    ∃ x : ℂ, ‖x-z‖ ≤ s ∧ f x = f z + h := by
  have b (w : ℂ) (hw : w ∈ closedBall z s) : ‖w‖ ≤ 1/4 :=
    (norm_le_of_mem_closedBall hw).trans l
  have sub : closedBall z s ⊆ disk := fun w hw ↦
    mem_ball_zero_iff.mpr ((b w hw).trans_lt (by norm_num))
  have d := norm_pos_iff.mpr (i.deriv_ne_zero isOpen_ball Charts.center_mem (a _ Charts.center_mem))
  have r (w : ℂ) (hw : w ∈ closedBall z s) : ‖deriv f 0‖ / 3 ≤ ‖deriv f w‖ := by
    have u := (Univalent.recentered a i (mem_ball_zero_iff.mp (sub hw))).2
    have l := b w hw
    have v : (1+‖w‖)^3 ≤ (5/4:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith [mul_le_mul_of_nonneg_left v (norm_nonneg (deriv f w)),
      mul_le_mul_of_nonneg_right l d.le,norm_nonneg (deriv f w)]
  obtain ⟨x,hx,e⟩ := DiskShift.inner_ball a i sub p (by positivity) r
    (show f z + h ∈ _ from mem_ball.mpr (by
      rw [dist_eq_norm,add_sub_cancel_left]
      linarith))
  exact ⟨x,by rw [← dist_eq_norm]; exact mem_closedBall.mp hx,e⟩

public theorem chart_shift {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f disk)
    (i : InjOn f disk) {z h : ℂ} {s : ℝ} (p : 0 ≤ s) (l : ‖z‖ + s ≤ 1/4)
    (small : 3*‖h‖ < s*‖deriv f 0‖) :
    ∃ x : ℂ, ‖x‖ ≤ ‖z‖+s ∧ f x = f z + h := by
  obtain ⟨x,hx,e⟩ := chart_shift_dist a i p l small
  exact ⟨x,norm_le_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_eq_norm])),e⟩

end
end MandelbrotArea.Periods.Renorm
