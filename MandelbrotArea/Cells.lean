module

public import MandelbrotArea.Certificate
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting certified dyadic squares
-/

open Filter Metric Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- Mesh of half-open cells covering [-3,3) × [-3,3). -/
@[expose] public def indices (n : ℕ) :=
  Finset.range (6*2^n) ×ˢ Finset.range (6*2^n)

@[expose] public def coord (n i : ℕ) : ℝ := -3 + i * mesh n

@[expose] public def corner (n : ℕ) (k : ℕ × ℕ) : ℂ :=
  ⟨coord n k.1, coord n k.2⟩

@[expose] public def stripe (n i : ℕ) := Ico (coord n i) (coord n i + mesh n)

@[expose] public def cell (n : ℕ) (k : ℕ × ℕ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (stripe n k.1 ×ˢ stripe n k.2)

public lemma cell_measurable (n : ℕ) (k : ℕ × ℕ) : MeasurableSet (cell n k) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

public lemma cell_volume (n : ℕ) (k : ℕ × ℕ) :
    volume (cell n k) = ENNReal.ofReal (mesh n) * ENNReal.ofReal (mesh n) := by
  rw [cell, stripe, stripe, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ico, add_sub_cancel_left]

private lemma stripe_unique {n i j : ℕ} {x : ℝ} (hi : x ∈ stripe n i) (hj : x ∈ stripe n j) :
    i = j := by
  have aux {a b : ℕ} (ha : x ∈ stripe n a) (hb : x ∈ stripe n b) : b ≤ a := by
    by_contra! lt
    have le : (a:ℝ)+1 ≤ b := by exact_mod_cast lt
    have h := hb.1.trans_lt ha.2
    unfold coord at h
    nlinarith [mul_le_mul_of_nonneg_right le (mesh_pos n).le]
  exact le_antisymm (aux hj hi) (aux hi hj)

private lemma cover_stripe (n : ℕ) {x : ℝ} (hx : x ∈ Ico (-3 : ℝ) 3) :
    ∃ i < 6*2^n, x ∈ stripe n i := by
  obtain ⟨hl,hu⟩ := hx
  have hm := mesh_pos n
  have pos := div_nonneg (show 0 ≤ x+3 by linarith) hm.le
  refine ⟨⌊(x+3)/mesh n⌋₊, (Nat.floor_lt pos).mpr ?_, ?_⟩
  · rw [div_lt_iff₀ hm]
    push_cast
    unfold mesh
    rw [div_pow, one_pow]
    field_simp
    linarith
  · have low := (le_div_iff₀ hm).mp (Nat.floor_le pos)
    have high := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one ((x+3)/mesh n))
    simp only [stripe, mem_Ico, coord]
    constructor <;> linarith

@[expose] public def square : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ico (-3:ℝ) 3 ×ˢ Ico (-3:ℝ) 3)

public lemma square_volume : volume square = ENNReal.ofReal 36 := by
  rw [square, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

public lemma square_finite : volume square ≠ ⊤ := by rw [square_volume]; finiteness

public lemma M_square : M ⊆ square := by
  intro c hc
  have h : ‖c‖ ≤ 2 := critical_bound hc 0
  have f {x : ℝ} (hx : |x| ≤ 2) : x ∈ Ico (-3:ℝ) 3 := by
    obtain ⟨a,b⟩ := abs_le.mp hx
    constructor <;> linarith
  exact ⟨f ((Complex.abs_re_le_norm c).trans h), f ((Complex.abs_im_le_norm c).trans h)⟩

public lemma cover_cells {c : ℂ} (hc : c ∈ square) (n : ℕ) :
    ∃ k ∈ indices n, c ∈ cell n k := by
  obtain ⟨i,hi,xi⟩ := cover_stripe n (show c.re ∈ Ico (-3:ℝ) 3 from hc.1)
  obtain ⟨j,hj,yj⟩ := cover_stripe n (show c.im ∈ Ico (-3:ℝ) 3 from hc.2)
  exact ⟨(i,j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩,
    xi, yj⟩

public lemma cell_in_square {n : ℕ} {k : ℕ × ℕ} (hk : k ∈ indices n) : cell n k ⊆ square := by
  have f {i : ℕ} (hi : i ∈ Finset.range (6*2^n)) : stripe n i ⊆ Ico (-3:ℝ) 3 := by
    have le : (i : ℝ)+1 ≤ 6*2^n := by exact_mod_cast Finset.mem_range.mp hi
    have e : (6:ℝ)*2^n * mesh n = 6 := by
      rw [mesh, div_pow, one_pow]
      field_simp
    intro x hx
    obtain ⟨l,u⟩ := hx
    unfold coord at l u
    have hm := (mesh_pos n).le
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hm],
      by linarith [mul_le_mul_of_nonneg_right le hm]⟩
  obtain ⟨i,j⟩ := Finset.mem_product.mp hk
  exact fun _ hc ↦ ⟨f i hc.1, f j hc.2⟩

public lemma cell_radius {c : ℂ} {n : ℕ} {k : ℕ × ℕ} (hc : c ∈ cell n k) :
    ‖c - corner n k‖ ≤ 2 * mesh n := by
  have small {x : ℝ} {i : ℕ} (h : x ∈ stripe n i) : |x-coord n i| ≤ mesh n := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2]
  have h : c.re ∈ stripe n k.1 ∧ c.im ∈ stripe n k.2 := hc
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (small h.1) (small h.2))

@[expose] public def region (n : ℕ) (s : Finset (ℕ × ℕ)) := ⋃ k ∈ s, cell n k

public theorem region_area (n : ℕ) (s : Finset (ℕ × ℕ)) :
    volume.real (region n s) = s.card * mesh n ^ 2 := by
  have dis : (s : Set (ℕ × ℕ)).PairwiseDisjoint (cell n) := by
    intro k _ l _ ne
    apply disjoint_left.mpr
    intro c hk hl
    have h : c.re ∈ stripe n k.1 ∧ c.im ∈ stripe n k.2 := hk
    have e : c.re ∈ stripe n l.1 ∧ c.im ∈ stripe n l.2 := hl
    exact ne (Prod.ext (stripe_unique h.1 e.1) (stripe_unique h.2 e.2))
  rw [region, measureReal_biUnion_finset dis (fun k _ ↦ cell_measurable n k)
    (fun k _ ↦ by rw [cell_volume]; finiteness)]
  simp [measureReal_def, cell_volume, ENNReal.toReal_ofReal (mesh_pos n).le, pow_two]

/-- Tail intersections recover the set even if the selected meshes
are not nested. -/
public theorem counted_area {S : Set ℂ} (hS : S ⊆ square) (s : ℕ → Finset (ℕ × ℕ))
    (sound : ∀ n, region n (s n) ⊆ S)
    (complete : ∀ c ∈ S, ∀ᶠ n in atTop, c ∈ region n (s n)) :
    Tendsto (fun n ↦ (s n).card * mesh n ^ 2) atTop (𝓝 (volume.real S)) := by
  let T (n : ℕ) := ⋂ j ≥ n, region j (s j)
  have mono : Monotone T := fun _ _ h _ hc ↦ mem_iInter₂.mpr fun j hj ↦
    mem_iInter₂.mp hc j (h.trans hj)
  have sub (n : ℕ) : T n ⊆ region n (s n) := fun _ h ↦ mem_iInter₂.mp h n le_rfl
  have e : (⋃ n, T n) = S := by
    refine Subset.antisymm (iUnion_subset fun n ↦ (sub n).trans (sound n)) ?_
    intro c hc
    obtain ⟨n,h⟩ := eventually_atTop.mp (complete c hc)
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr h⟩
  have fin := measure_ne_top_of_subset hS square_finite
  have lim := tendsto_measure_iUnion_atTop (μ := volume) mono
  rw [e] at lim
  have low : Tendsto (fun n ↦ volume.real (T n)) atTop (𝓝 (volume.real S)) :=
    (ENNReal.tendsto_toReal fin).comp lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [← region_area]
    exact measureReal_mono (sub n) (measure_ne_top_of_subset (sound n) fin)
  · intro n
    dsimp only
    rw [← region_area]
    exact measureReal_mono (sound n) fin

public theorem cell_centers {c : ℂ} {k : ℕ → ℕ × ℕ} (h : ∀ n, c ∈ cell n (k n)) :
    Tendsto (fun n ↦ corner n (k n)) atTop (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have d := mesh_tendsto.const_mul 2
  rw [mul_zero] at d
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ by rw [dist_comm, dist_eq_norm]; exact cell_radius (h n)) d

end
end MandelbrotArea.Periods
