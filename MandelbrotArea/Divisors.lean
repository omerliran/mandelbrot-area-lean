module

public import MandelbrotArea.AllPeriods
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Measure.Real

/-!
# Period tests are the divisor transform of exact-period areas
-/

open Filter Set Function MeasureTheory

namespace MandelbrotArea.Periods
noncomputable section

private lemma lower_period {c z : ℂ} {n q : ℕ} (h : Attracts c z n)
    (hp : IsPeriodicPt (quad c) q z) (dvd : q ∣ n) : c ∈ test q := by
  obtain ⟨k,rfl⟩ := dvd
  obtain ⟨μ,d,hm⟩ := h.derivative
  have hd := (state c z q).2.iterate z hp k
  rw [← iterate_mul] at hd
  rw [d.unique hd, norm_pow] at hm
  exact ⟨z,(state c z q).1.trans hp,lt_of_pow_lt_pow_left₀ k zero_le_one
    (by simpa using hm)⟩

public lemma layer_minimal {c z : ℂ} {q : ℕ} (hc : c ∈ layer q) (h : Attracts c z q) :
    minimalPeriod (quad c) z = q := by
  have hp : IsPeriodicPt (quad c) q z := h.fix
  have d := hp.minimalPeriod_dvd
  exact le_antisymm (Nat.le_of_dvd h.pos d) (le_of_not_gt fun small ↦
    (mem_layer.mp hc).2 _ small (lower_period h (isPeriodicPt_minimalPeriod _ _) d))

public theorem test_of_layer {c : ℂ} {q : ℕ} (hc : c ∈ layer q) (n : ℕ) :
    c ∈ test n ↔ 0 < n ∧ q ∣ n := by
  obtain ⟨z,hz⟩ := mem_test.mp hc.1
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_test.mp h
    have periodic : IsPeriodicPt (quad c) n z := hw.fixes hz
    exact ⟨hw.pos, layer_minimal hc hz ▸ periodic.minimalPeriod_dvd⟩
  · rintro ⟨hn,k,rfl⟩
    have hk := (Nat.pos_of_mul_pos_left hn).ne'
    obtain ⟨μ,d,hm⟩ := hz.derivative
    have e := d.iterate z hz.fix k
    rw [← iterate_mul] at e
    refine mem_test.mpr ⟨z,hn,?_,μ^k,e,?_⟩
    · rw [iterate_mul, iterate_fixed hz.fix]
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hm hk

public theorem divisor_transform (n : ℕ) :
    volume.real (test n) =
      ∑' q : ℕ, if 0 < n ∧ q ∣ n then volume.real (layer q) else 0 := by
  let s := fun q ↦ layer q ∩ test n
  have e : (⋃ q, s q) = test n := by
    dsimp only [s]
    rw [← iUnion_inter, union_layer, inter_eq_self_of_subset_right (subset_iUnion test n)]
  have dis : Pairwise (Disjoint on s) := fun _ _ h ↦
    (layer_disjoint h).mono inter_subset_left inter_subset_left
  have fin (q : ℕ) : volume (s q) ≠ ⊤ :=
    measure_ne_top_of_subset (inter_subset_right.trans (test_subset n)) Interior.finite_M
  have h := measure_iUnion (μ := volume) dis
    (fun q ↦ (layer_measurable q).inter (measurable_test n))
  rw [e] at h
  rw [measureReal_def, h, ENNReal.tsum_toReal_eq fin]
  apply tsum_congr
  intro q
  by_cases hq : 0 < n ∧ q ∣ n
  · have hs : s q = layer q :=
      inter_eq_self_of_subset_left (fun _ hc ↦ (test_of_layer hc n).mpr hq)
    simp [hq, hs, measureReal_def]
  · have hs : s q = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hc ↦ hq ((test_of_layer hc.1 n).mp hc.2)
    simp [hs,hq]

end
end MandelbrotArea.Periods
