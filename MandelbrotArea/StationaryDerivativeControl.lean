module

public import MandelbrotArea.StationaryAbsorb
import MandelbrotArea.StationaryRegularSet
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform derivative control for the return displacement

A compact neighborhood of the regular set under consideration keeps
the moving coefficients away from zero and their derivatives bounded.
The short segment from a point to its return stays in this neighborhood.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}

private lemma coefficient_bounds
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (dt : TendstoLocallyUniformlyOn (fun i ↦ deriv (A i).q) (deriv q) (U : Filter ι) (E A U)ᶜ)
    (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    ∃ m L : ℝ, 0 < m ∧ 0 < L ∧ ∀ᶠ i in (U : Filter ι), ∀ z ∈ K,
      AnalyticAt ℂ (A i).q z ∧ m ≤ ‖(A i).q z‖ ∧ ‖(A i).q z‖ ≤ L ∧ ‖deriv (A i).q z‖ ≤ L := by
  have mem : K ⊆ (E A U)ᶜ := fun _ h ↦ (sub h).1
  obtain ⟨δ, dp, clear⟩ := E_clear c mem
  have cont := an.continuousOn.mono mem
  obtain ⟨m, mp, lo⟩ := c.exists_forall_le' cont.norm (fun _ h ↦ norm_pos_iff.mpr (sub h).2)
  obtain ⟨B, hi⟩ := c.exists_bound_of_continuousOn cont
  have dc : ContinuousOn (deriv q) K := fun z hz ↦
    (an z (mem hz)).deriv.continuousAt.continuousWithinAt
  obtain ⟨D, slope⟩ := c.exists_bound_of_continuousOn dc
  have v := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact c).mp (t.mono mem)
  have d := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact c).mp (dt.mono mem)
  refine ⟨m/2, |B|+|D|+1, half_pos mp, by positivity, ?_⟩
  filter_upwards [clear, Metric.tendstoUniformlyOn_iff.mp v _ (lt_min one_pos (half_pos mp)),
    Metric.tendstoUniformlyOn_iff.mp d _ one_pos] with i off close near z hz
  have n := close z hz
  have j := near z hz
  rw [dist_eq_norm, lt_min_iff] at n
  rw [dist_eq_norm] at j
  have diff := abs_le.mp ((abs_norm_sub_norm_le _ _).trans n.1.le)
  have diff' := abs_le.mp ((abs_norm_sub_norm_le _ _).trans j.le)
  refine ⟨(A i).q_local (fun h ↦ dp.not_ge ((off z hz z h).trans_eq (dist_self _))), ?_, ?_, ?_⟩
  · linarith only [lo z hz, n.2, norm_sub_norm_le (q z) ((A i).q z)]
  · linarith only [hi z hz, diff.1, le_abs_self B, abs_nonneg D]
  · linarith only [slope z hz, diff'.1, le_abs_self D, abs_nonneg B]

private lemma slope_lower {a : ℂ} (h : ‖a - 1‖ ≤ 1) : 1 ≤ ‖a + 1‖ := by
  have d := norm_sub_norm_le (2:ℂ) (a+1)
  rw [Complex.norm_two, norm_sub_rev, show a+1-2 = a-1 by ring] at d
  linarith only [d, h]

/-- On every compact set of regular points, the displacement and relative
pullback change control the derivative of the displacement. -/
public theorem derivative_control
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (dt : TendstoLocallyUniformlyOn (fun i ↦ deriv (A i).q) (deriv q) (U : Filter ι) (E A U)ᶜ)
    (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (U : Filter ι), ∀ z ∈ K,
      ‖deriv (fun w ↦ (A i).Hret w - w) z‖ ≤
        C * (‖(A i).Hret z-z‖ + ‖relative (A i).q (A i).Hret z‖) := by
  obtain ⟨r, rp, inside⟩ := c.exists_cthickening_subset_open (regular_open an) sub
  obtain ⟨m, L, mp, lp, bounds⟩ := coefficient_bounds an t dt _ c.cthickening inside
  obtain ⟨R, size⟩ := c.isBounded.subset_closedBall (0:ℂ)
  refine ⟨L/m, div_pos lp mp, ?_⟩
  filter_upwards [bounds, return_close mu R (lt_min rp one_pos)] with i b close z hz
  obtain ⟨step, slope⟩ := close z (size hz)
  have endpt : (A i).Hret z ∈ closedBall z r :=
    mem_closedBall.mpr ((dist_eq_norm _ _).trans_le (step.trans (min_le_left _ _)))
  have disk : closedBall z r ⊆ cthickening r K := closedBall_subset_cthickening hz r
  have base := b z (self_subset_cthickening K hz)
  refine derivative_estimate mp ((A i).G_entire (A i).p z)
    (norm_pos_iff.mp (mp.trans_le base.2.1)) (b _ (disk endpt)).2.1 base.2.2.1
    (slope_lower (slope.trans (min_le_right _ _))) ?_
  exact (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ (b w (disk hw)).1.differentiableAt)
    (fun w hw ↦ (b w (disk hw)).2.2.2) (mem_closedBall_self rp.le) endpt

end MandelbrotArea.Periods.Stationary.Focus
