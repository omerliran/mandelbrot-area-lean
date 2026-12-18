module

public import MandelbrotArea.FiniteBoundary
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Hausdorff convergence of rows of exact critical portraits

The period threshold works for all first entry times simultaneously,
including time zero for centers.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open MeasureTheory ReturnRatio

public lemma small_inradius (p : 0 < r) :
    ∀ᶠ n in atTop, ∀ b : ↑centers, index b = n → inradius b < r := by
  have t := centers_total.summable.tendsto_cofinite_zero.eventually_lt_const
    (show 0 < π*r^2 from mul_pos Real.pi_pos (pow_pos p _))
  let s := {b : ↑centers | volume.real (componentOf b).val < π*r^2}ᶜ
  have h : s.Finite := t
  obtain ⟨N,g⟩ := (h.image index).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn b hb
  have u : volume.real (componentOf b).val < π*r^2 := by
    by_contra e
    exact hn.not_ge (g ⟨b,e,hb⟩)
  by_contra! l
  have d : ball b.val r ⊆ (componentOf b).val :=
    (ball_subset_ball l).trans (center_disk b ball_infDist_compl_subset)
  have y := measureReal_mono (μ := volume) d (measure_ne_top_of_subset
    (component_sub _) Interior.finite_M)
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal,NNReal.coe_real_pi] at y
  exact u.not_ge ((mul_comm π _).trans_le y)

public theorem close_to_boundary (p : 0 < r) :
    ∀ᶠ n in atTop, ∀ k : ℕ, ∀ c, Exact k n c → ∃ z ∈ frontier M, dist c z < r := by
  filter_upwards [small_inradius p] with n h k c e
  rcases Nat.eq_zero_or_pos k with d|d
  · subst k
    obtain ⟨b,rfl,y⟩ := center_iff.mp e
    obtain ⟨z,m,u⟩ := nearest b
    exact ⟨z,m,u.symm.trans_lt (h b y)⟩
  · exact ⟨c,e.boundary d,by simpa using p⟩

public theorem portrait_limit (p : 0 < r) :
    ∀ᶠ n in atTop, ∀ k : ℕ, hausdorffDist (row k n : Set ℂ) (frontier M) < r := by
  filter_upwards [close_to_boundary (half_pos p),plentiful (half_pos p)] with n f g k
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos p).le ?_ ?_) (half_lt_self p)
  · intro c h
    obtain ⟨z,v,w⟩ := f k c (mem_row.mp h)
    exact ⟨z,v,w.le⟩
  · intro z hz
    obtain ⟨c,d,t⟩ := g k z hz
    exact ⟨c,mem_row.mpr t,(dist_comm z c).trans_le (mem_ball.mp d).le⟩

public theorem hausdorff (entry : ℕ → ℕ) :
    Tendsto (fun n ↦ hausdorffDist (row (entry n) n : Set ℂ) (frontier M))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε h ↦ ?_
  filter_upwards [portrait_limit h] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] using hn (entry n)

end
end MandelbrotArea.Periods.CenterCount
