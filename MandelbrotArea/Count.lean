module

public import MandelbrotArea.Arithmetic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact limits of integer counts for the two area questions

A square is selected by one finite witness, using rational arithmetic.
A disjoint test excludes squares whose parameters all escape.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Grid
noncomputable section

public lemma selected_subset (n : ℕ) : region n (selected n) ⊆ ⋃ q, test q := by
  intro c hc
  obtain ⟨k,hk,hit⟩ := mem_iUnion₂.mp hc
  obtain ⟨_,q,_,m,_,j,_,pass⟩ := (selected_iff n k).mp hk
  exact mem_iUnion.mpr ⟨q,passes_sound (mesh_pos j) (cell_radius hit) pass⟩

private lemma radius_limit : Tendsto (fun n ↦ 2 * mesh n) atTop (𝓝 0) := by
  simpa using mesh_tendsto.const_mul 2

public lemma selected_eventually (c : ℂ) (hc : c ∈ ⋃ q, test q) :
    ∀ᶠ n in atTop, c ∈ region n (selected n) := by
  choose k hk hit using cover_cells (M_square (all_subset hc))
  obtain ⟨q,m,j,good⟩ := eventually_passes hc (cell_centers hit) radius_limit
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop m, eventually_ge_atTop j, good]
    with n hq hm hj h
  exact mem_iUnion₂.mpr ⟨k n,(selected_iff n _).mpr ⟨hk n,q,hq,m,hm,j,hj,h⟩, hit n⟩

public lemma inside_area (n : ℕ) : (inside n : ℝ) = volume.real (region n (selected n)) := by
  simp [inside, region_area, val_halfPower]

public lemma sum_area : (∑' q, volume.real (layer q)) = volume.real (⋃ q, test q) := by
  rw [period_sum.tsum_eq, exceptional, measureReal_sdiff all_subset
    (MeasurableSet.iUnion measurable_test) Interior.finite_M, sub_sub_cancel]

/-- The sum over all exact periods as a single limit of dyadic rationals.
Neither a measure nor an integral is used by the algorithm. -/
public theorem inside_limit :
    Tendsto (fun n ↦ (inside n : ℝ)) atTop (𝓝 (∑' q, volume.real (layer q))) := by
  simp only [inside_area, region_area, sum_area]
  exact counted_area (all_subset.trans M_square) selected selected_subset selected_eventually

public theorem inside_le (n : ℕ) : (inside n : ℝ) ≤ ∑' q, volume.real (layer q) := by
  rw [sum_area, inside_area]
  exact measureReal_mono (selected_subset n) (measure_ne_top_of_subset all_subset Interior.finite_M)

public lemma escaped_subset (n : ℕ) : region n (escaped n) ⊆ square \ M := by
  intro c hc
  obtain ⟨k,hk,hit⟩ := mem_iUnion₂.mp hc
  obtain ⟨hi,m,_,large⟩ := (escaped_iff n k).mp hk
  refine ⟨cell_in_square hi hit,fun h ↦ ?_⟩
  have close := cell_radius hit
  have b := (error_bound close close close m).1
  rw [(state _ _ _).1, (state _ _ _).1, ← critical_eq, ← critical_eq] at b
  have small : ‖critical m (corner n k)‖ ≤ 2 +
      error (corner n k) (corner n k) (2*mesh n) (2*mesh n) m := by
    linarith [critical_bound h m, norm_sub_norm_le (critical m (corner n k)) (critical m c),
      norm_sub_rev (critical m (corner n k)) (critical m c)]
  exact large.not_ge (pow_le_pow_left₀ (norm_nonneg _) small _)

private lemma exit_witness {c : ℂ} (hc : c ∉ M) : ∃ m, 2 < ‖critical m c‖ := by
  by_contra! h
  apply hc
  refine ⟨2,?_⟩
  rintro (_ | n)
  · simp
  · rw [Function.iterate_succ_apply]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    change ‖(quad c)^[n] c‖ ≤ 2
    rw [← critical_eq]
    exact h n

public lemma escaped_eventually (c : ℂ) (hc : c ∈ square \ M) :
    ∀ᶠ n in atTop, c ∈ region n (escaped n) := by
  choose k hk hit using cover_cells hc.1
  obtain ⟨m,hm⟩ := exit_witness hc.2
  have op : IsOpen {w : ℂ × ℝ | (2 + error w.1 w.1 w.2 w.2 m)^2 < ‖critical m w.1‖^2} :=
    isOpen_lt ((continuous_const.add
      (continuous_error continuous_fst continuous_fst continuous_snd continuous_snd m)).pow 2)
      (((critical_entire m).continuous.comp continuous_fst).norm.pow 2)
  have s : (2 + error c c 0 0 m)^2 < ‖critical m c‖^2 := by
    rw [error_zero, add_zero]
    nlinarith
  have good := ((cell_centers hit).prodMk_nhds radius_limit).eventually
    (op.eventually_mem (x := (c,0)) s)
  filter_upwards [eventually_ge_atTop m, good] with n hn h
  exact mem_iUnion₂.mpr ⟨k n,(escaped_iff n _).mpr ⟨hk n,m,hn,h⟩,hit n⟩

public lemma outside_area (n : ℕ) : (outside n : ℝ) = volume.real (region n (escaped n)) := by
  simp [outside, region_area, val_halfPower]

public lemma exterior_area : volume.real (square \ M) = 36 - volume.real M := by
  rw [measureReal_sdiff M_square M_measurable square_finite]
  simp [measureReal_def, square_volume]

public theorem outside_limit :
    Tendsto (fun n ↦ (outside n : ℝ)) atTop (𝓝 (36 - volume.real M)) := by
  simp only [outside_area, region_area, ← exterior_area]
  exact counted_area sdiff_subset escaped escaped_subset escaped_eventually

public theorem outside_le (n : ℕ) : (outside n : ℝ) ≤ 36 - volume.real M := by
  rw [outside_area, ← exterior_area]
  exact measureReal_mono (escaped_subset n) (measure_ne_top_of_subset sdiff_subset square_finite)

/-- Every mesh gives a certified rational upper estimate of the missing area. -/
public theorem exceptional_le_gap (n : ℕ) : volume.real exceptional ≤ (gap n : ℝ) := by
  have h := inside_le n
  rw [period_sum.tsum_eq] at h
  unfold gap
  push_cast
  linarith [outside_le n]

/-- The gap uses rational arithmetic only, including in the escape test. -/
public theorem gap_limit :
    Tendsto (fun n ↦ (gap n : ℝ)) atTop (𝓝 (volume.real exceptional)) := by
  have h := (outside_limit.const_sub 36).sub inside_limit
  rw [sub_sub_cancel, period_sum.tsum_eq, sub_sub_cancel] at h
  simpa [gap] using h

/-- A purely arithmetic criterion with one universal and one existential
integer quantifier. Each individual comparison is decidable. -/
public theorem zero_iff :
    volume exceptional = 0 ↔ ∀ j : ℕ, ∃ n, gap n < halfPower j := by
  rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset
    (show exceptional ⊆ M from sdiff_subset) Interior.finite_M)]
  constructor
  · intro e j
    have h := gap_limit
    rw [e] at h
    obtain ⟨n,hn⟩ := (h.eventually_lt_const (mesh_pos j)).exists
    rw [← val_halfPower] at hn
    exact ⟨n,by exact_mod_cast hn⟩
  · intro h
    apply le_antisymm _ measureReal_nonneg
    by_contra! pos
    obtain ⟨j,hj⟩ := (mesh_tendsto.eventually_lt_const pos).exists
    obtain ⟨n,hn⟩ := h j
    rw [← val_halfPower] at hj
    exact hj.not_ge ((exceptional_le_gap n).trans (by exact_mod_cast hn.le))

end
end MandelbrotArea.Periods.Grid
