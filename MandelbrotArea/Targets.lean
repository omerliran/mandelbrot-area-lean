module

public import MandelbrotArea.Count
public import MandelbrotArea.Lambert
public import MandelbrotArea.Split
public import MandelbrotArea.Rate
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Joint criteria for the exceptional area and the attracting area

The analytic and rational approaches meet at exactly the same
quantities. All statements here are unconditional equivalences.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The part of the boundary left by the null-set arguments. -/
@[expose] public def remainingBoundary : Set ℂ :=
  {c | c ∈ frontier M ∧ c ∈ residual ∧ Controlled c ∧ SlowRate c}

public theorem boundary_reduction : volume (frontier M) = volume remainingBoundary := by
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual, controlled_ae]
    with c h hctrl
  refine ⟨fun hc ↦ ?_,fun hc ↦ hc.1⟩
  have he := frontier_subset hc
  have ctrl := hctrl he.1
  exact ⟨hc,h.mp he,ctrl,slowRate_of_controlled ctrl⟩

public theorem remaining_iff :
    volume exceptional = 0 ↔ volume remainingBoundary = 0 ∧
      interior M ⊆ closure (⋃ q, test q) := by
  rw [exceptional_null_iff, boundary_reduction]

/-- Each interval uses two rational endpoints. Their common intersection
has length exactly the exceptional area. -/
public theorem intervals :
    (⋂ n : ℕ, Icc (Grid.inside n : ℝ) (36 - (Grid.outside n : ℝ))) =
      Icc (∑' q, volume.real (layer q)) (volume.real M) := by
  ext K
  rw [mem_iInter]
  constructor
  · intro h
    have lim := Grid.outside_limit.const_sub 36
    rw [sub_sub_cancel] at lim
    exact ⟨le_of_tendsto Grid.inside_limit (Eventually.of_forall fun n ↦ (h n).1),
      ge_of_tendsto lim (Eventually.of_forall fun n ↦ (h n).2)⟩
  · intro h n
    exact ⟨(Grid.inside_le n).trans h.1,h.2.trans (by linarith [Grid.outside_le n])⟩

/-- A direct check on a proposed closed value K for the joint problem.
When K is rational, every fixed pair (j,n) requires rational operations only. -/
public theorem joint_iff (K : ℝ) :
    (volume exceptional = 0 ∧ (∑' q, volume.real (layer q)) = K) ↔
      ∀ j : ℕ, ∃ n : ℕ, K - mesh j < (Grid.inside n : ℝ) ∧
        36 - (Grid.outside n : ℝ) < K + mesh j := by
  have fin := measure_ne_top_of_subset (show exceptional ⊆ M from sdiff_subset) Interior.finite_M
  have lo := Grid.inside_limit
  have up := Grid.outside_limit.const_sub 36
  rw [sub_sub_cancel] at up
  constructor
  · rintro ⟨hz,hs⟩ j
    have e : volume.real M = K := by
      rw [period_sum.tsum_eq, (measureReal_eq_zero_iff fin).mpr hz, sub_zero] at hs
      exact hs
    rw [hs] at lo
    rw [e] at up
    exact ((lo.eventually_const_lt (sub_lt_self K (mesh_pos j))).and
      (up.eventually_lt_const (lt_add_of_pos_right K (mesh_pos j)))).exists
  · intro h
    have a : K ≤ ∑' q, volume.real (layer q) := by
      have l := mesh_tendsto.const_sub K
      rw [sub_zero] at l
      refine le_of_tendsto l (Eventually.of_forall fun j ↦ ?_)
      obtain ⟨n,hn,_⟩ := h j
      exact hn.le.trans (Grid.inside_le n)
    have b : volume.real M ≤ K := by
      have l := mesh_tendsto.const_add K
      rw [add_zero] at l
      refine ge_of_tendsto l (Eventually.of_forall fun j ↦ ?_)
      obtain ⟨n,_,hn⟩ := h j
      exact le_trans (by linarith [Grid.outside_le n]) hn.le
    rw [period_sum.tsum_eq] at a ⊢
    rw [← measureReal_eq_zero_iff fin]
    have hp : 0 ≤ volume.real exceptional := measureReal_nonneg
    constructor <;> linarith

end
end MandelbrotArea.Periods
