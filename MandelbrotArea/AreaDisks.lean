module

public import MandelbrotArea.Multiplicity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area-normalized distances, with no depth labels

A fresh finite collection may be selected at each scale. Only the number
of components and their areas relative to the squared distances matter.
The area in the test can be replaced by a finite Taylor prefix, or by
the first coefficient alone to give a stronger sufficient condition.
-/

open Set Filter MeasureTheory Metric
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def areaDisks (k n : ℕ) : Neighborhoods where
  region U := U.val ∪ closedBall (central U).val (√(k*n*volume.real U.val/π))
  measurable U := (component_open U.property).measurableSet.union measurableSet_closedBall
  contains _ := subset_union_left
  finite U := measure_union_ne_top (measure_ne_top_of_subset (component_sub U) Interior.finite_M)
    measure_closedBall_lt_top.ne

public lemma areaDisks_bound (k n : ℕ) (p : 0 < n) (U : ↑components) :
    volume.real ((areaDisks k n).region U) ≤ ((k:ℝ)+1)*n*volume.real U.val := by
  refine (measureReal_union_le (μ := volume) _ _).trans ?_
  have t : 0 ≤ (k:ℝ)*n*volume.real U.val/π := by positivity
  rw [measureReal_def (s := closedBall _ _),Complex.volume_closedBall,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),ENNReal.coe_toReal,
    NNReal.coe_real_pi,Real.sq_sqrt t,div_mul_cancel₀ _ Real.pi_pos.ne']
  have le := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast p)
    (component_area_pos U).le
  linarith

/-- A condition on finite sets with no ordering or nesting hypothesis. -/
@[expose] public def Ample (c : ℂ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑components, s.card = n ∧
    ∀ U ∈ s, (dist c (central U).val)^2 * π ≤ K*n*volume.real U.val

public theorem ample_coverage {c : ℂ} (h : Ample c) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∃ s : Finset ↑components, s.card = n ∧
      ∀ U ∈ s, c ∈ (areaDisks k n).region U := by
  obtain ⟨K,_,t⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt K
  refine ⟨k,?_⟩
  filter_upwards [t] with n e
  obtain ⟨s,num,m⟩ := e
  refine ⟨s,num,fun U hu ↦ Or.inr (mem_closedBall.mpr (Real.le_sqrt_of_sq_le ?_))⟩
  rw [le_div_iff₀ Real.pi_pos]
  exact (m U hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk.le (by positivity)) measureReal_nonneg)

public theorem ample_null : volume {c : ℂ | c ∈ M ∧ Ample c} = 0 := by
  have t := ae_all_iff.mpr (fun k ↦ Neighborhoods.sparse (areaDisks k)
    (by positivity : 0 < (k:ℝ)+1) (areaDisks_bound k))
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [t] with c hc h
  obtain ⟨k,w⟩ := ample_coverage h.2
  exact hc k h.1 w

/-- Finite arithmetic witnesses suffice even for very distorted components. -/
public theorem ample_iff_prefix (c : ℂ) :
    Ample c ↔ ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑components,
      s.card = n ∧ ∀ U ∈ s, ∃ m,
        (dist c (central U).val)^2 * π ≤ K*n*prefixArea U m := by
  constructor
  · rintro ⟨K,p,h⟩
    refine ⟨2*K,by positivity,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨s,num,m⟩ := hn
    refine ⟨s,num,fun U hu ↦ ?_⟩
    obtain ⟨j,t⟩ := prefix_half U
    exact ⟨j,(m U hu).trans ((mul_le_mul_of_nonneg_left t (by positivity :
      0 ≤ K*n)).trans_eq (by ring))⟩
  · rintro ⟨K,p,h⟩
    refine ⟨K,p,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨s,num,m⟩ := hn
    refine ⟨s,num,fun U hu ↦ ?_⟩
    obtain ⟨j,t⟩ := m U hu
    exact t.trans (mul_le_mul_of_nonneg_left (prefix_le U j) (by positivity))

public theorem ample_of_scores {c : ℂ} (U : ℕ → ↑components) (inj : Function.Injective U)
    {K : ℝ} (p : 0 < K) (h : ∀ j, score c (U j) ≤ K*((j:ℝ)+1)) : Ample c := by
  classical
  refine ⟨K,p,Eventually.of_forall fun n ↦ ⟨(Finset.range n).image U,?_,?_⟩⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  intro V hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have lt := Finset.mem_range.mp hj
  have u : (j:ℝ)+1 ≤ n := by exact_mod_cast lt
  have v := (h j).trans (mul_le_mul_of_nonneg_left u p.le)
  refine (mul_le_mul_of_nonneg_left (center_estimate (U j)).2 (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right v measureReal_nonneg

end
end MandelbrotArea.Periods
