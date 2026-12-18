module

public import MandelbrotArea.DiametricPull
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Inner disks for pullbacks of a real orbit
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

public lemma image (p : 0 < r) (u : r < R)
    (h : AnalyticOnNhd ℂ g (ball z R)) (k : InjOn g (ball z R))
    (l : ∀ w ∈ sphere z r, s ≤ dist (g w) (g z)) :
    ball (g z) s ⊆ g '' closedBall z r := by
  let K := g '' closedBall z r
  have a := closedBall_subset_ball (x:=z) u
  have cp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (h.continuousOn.mono a)
  have v : g z ∈ K := mem_image_of_mem g (mem_closedBall_self p.le)
  obtain ⟨y,hy,e⟩ := cp.exists_mem_frontier_infDist_compl_eq_dist v
  obtain ⟨w,m,rfl⟩ := cp.isClosed.frontier_subset hy
  have b : w ∈ sphere z r := by
    rw [mem_sphere]
    refine le_antisymm (mem_closedBall.mp m) (not_lt.mp fun t ↦ hy.2 ?_)
    obtain ⟨A,d,su⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (mem_ball.mpr t))
    have b := su.trans ball_subset_closedBall
    have q := koebe_quarter' (h.mono (b.trans a)) (k.mono (b.trans a))
    have n := norm_pos_iff.mpr (k.deriv_ne_zero isOpen_ball (a m) (h _ (a m)))
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _
      (show 0 < A*‖deriv g w‖/4 by positivity)) (q.trans (image_mono b)))
  have j := l w b
  rw [dist_comm,← e] at j
  exact (ball_subset_ball j).trans ball_infDist_compl_subset

public lemma contains (_p : 0 < R) (y : ℝ) :
    round (y-R) (y+R) = ball (y:ℂ) R := by
  rw [Doubling.round,show (y-R+(y+R))/2 = y by ring,show (y+R-(y-R))/2 = R by ring]

public lemma norm_growth (p : 0 < r) (u : 0 < R) (k : D ≠ 0)
    (a : ‖w‖ = r) (h : ‖w⁻¹-D⁻¹‖ ≤ R⁻¹) :
    r*R ≤ (R+r)*‖D‖ := by
  have e := norm_sub_norm_le D⁻¹ w⁻¹
  rw [norm_inv,norm_inv,a,norm_sub_rev] at e
  have z := norm_pos_iff.mpr k
  have b : ‖D‖⁻¹ ≤ R⁻¹+r⁻¹ := by linarith
  field_simp at b
  linarith only [b]

public lemma window (p : 0 < R) (e : (realMap c)^[n] x = y)
    (l : ∀ j < n, Q c (j+1) ∉ Ioo (y-R) (y+R)) :
    ∃ g : ℂ → ℂ, g (y:ℂ) = (x:ℂ) ∧ AnalyticOnNhd ℂ g (ball (y:ℂ) R) ∧
      (∀ z ∈ ball (y:ℂ) R, (quad (c:ℂ))^[n] (g z) = z) ∧
      ∀ z ∈ ball (y:ℂ) R,
        ‖(z-y)⁻¹ - (mulAt c x n*(g z-x))⁻¹‖ ≤ R⁻¹ := by
  obtain ⟨g,m,q⟩ := pull (A:=y-R) (B:=y+R) (by constructor <;> linarith) e l
  rw [contains p] at q
  refine ⟨g,m,fun _ t ↦ (q _ t).1,fun _ t ↦ (q _ t).2.1,fun z t ↦ ?_⟩
  have b := (q z t).2.2
  rw [show y-R-y = -R by ring,add_sub_cancel_left,inv_neg,round_center] at b
  exact (mem_ball_zero_iff.mp b).le

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
