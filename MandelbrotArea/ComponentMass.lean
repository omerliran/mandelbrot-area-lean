module

public import MandelbrotArea.Targets
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Area assigned to neighborhoods of the individual components

Choose a measurable region of positive finite area for each attracting
component. The regions can overlap. Spread the area of each component
uniformly over its own region and add. The total integral is exactly
the Lambert endpoint.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def attracting : Set ℂ := ⋃ n, test n
@[expose] public def components : Set (Set ℂ) := connectedComponentIn attracting '' attracting

public lemma attracting_open : IsOpen attracting := isOpen_iUnion isOpen_test

public lemma component_open {U : Set ℂ} (h : U ∈ components) : IsOpen U := by
  obtain ⟨x,_,rfl⟩ := h
  exact attracting_open.connectedComponentIn

public lemma component_nonempty {U : Set ℂ} (h : U ∈ components) : U.Nonempty := by
  obtain ⟨x,h,rfl⟩ := h
  exact ⟨x,mem_connectedComponentIn h⟩

public lemma components_disjoint : components.PairwiseDisjoint id := by
  rintro U ⟨x,_,rfl⟩ V ⟨y,_,rfl⟩ ne
  exact disjoint_left.mpr fun _ hx hy ↦ ne
    ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

public instance components_countable : Countable ↑components :=
  countable_coe_iff.mpr (components_disjoint.countable_of_isOpen
    (fun _ h ↦ component_open h) (fun _ h ↦ component_nonempty h))

public lemma components_cover : (⋃ U : ↑components, U.val) = attracting := by
  ext c
  constructor
  · intro h
    obtain ⟨⟨U,x,_,rfl⟩,hc⟩ := mem_iUnion.mp h
    exact connectedComponentIn_subset _ x hc
  · intro hc
    exact mem_iUnion.mpr ⟨⟨_,c,hc,rfl⟩,mem_connectedComponentIn hc⟩

public lemma component_sub (U : ↑components) : U.val ⊆ M :=
  (subset_iUnion (fun V : ↑components ↦ V.val) U).trans (by rw [components_cover]; exact all_subset)

public lemma component_area_pos (U : ↑components) : 0 < volume.real U.val :=
  ENNReal.toReal_pos ((component_open U.property).measure_pos volume
    (component_nonempty U.property)).ne' (measure_ne_top_of_subset (component_sub U) Interior.finite_M)

public lemma component_sum : ∑' U : ↑components, volume U.val = volume attracting := by
  have d : Pairwise (Function.onFun Disjoint (fun U : ↑components ↦ U.val)) :=
    fun U V h ↦ components_disjoint U.property V.property (fun e ↦ h (Subtype.ext e))
  exact (measure_iUnion d (fun U ↦ (component_open U.property).measurableSet)).symm.trans
    (congrArg volume components_cover)

public theorem component_endpoint :
    Tendsto (fun x ↦ 2 * L x - 4 * L (x^2)) (𝓝[<] 1)
      (𝓝 (∑' U : ↑components, volume.real U.val)) := by
  have e := congrArg ENNReal.toReal component_sum
  rw [ENNReal.tsum_toReal_eq (fun U ↦ measure_ne_top_of_subset
    (component_sub U) Interior.finite_M)] at e
  rw [show (∑' U : ↑components, volume.real U.val) = volume.real attracting from e]
  have h := lambert_endpoint
  rw [Grid.sum_area] at h
  exact h

/-- The regions are prescribed for all parameters at once. -/
public structure Neighborhoods where
  region : ↑components → Set ℂ
  measurable : ∀ U, MeasurableSet (region U)
  contains : ∀ U, U.val ⊆ region U
  finite : ∀ U, volume (region U) ≠ ∞

namespace Neighborhoods

variable (W : Neighborhoods)

public lemma pos (U : ↑components) : volume (W.region U) ≠ 0 :=
  ((component_open U.property).measure_pos volume (component_nonempty U.property)
    |>.trans_le (measure_mono (W.contains U))).ne'

@[expose] public def weight (U : ↑components) (c : ℂ) :=
  (W.region U).indicator (fun _ ↦ volume U.val / volume (W.region U)) c

@[expose] public def exposure (c : ℂ) := ∑' U : ↑components, W.weight U c

public lemma weight_measurable (U : ↑components) : Measurable (W.weight U) :=
  measurable_const.indicator (W.measurable U)

public lemma exposure_measurable : Measurable W.exposure := Measurable.tsum W.weight_measurable

public theorem integral : ∫⁻ c, W.exposure c ∂volume = volume attracting := by
  unfold exposure
  rw [lintegral_tsum (fun U ↦ (W.weight_measurable U).aemeasurable), ← component_sum]
  apply tsum_congr
  intro U
  unfold weight
  rw [lintegral_indicator (W.measurable U),setLIntegral_const,
    ENNReal.div_mul_cancel (W.pos U) (W.finite U)]

public lemma exposure_finite : ∀ᵐ c : ℂ ∂volume, W.exposure c < ∞ := by
  refine ae_lt_top W.exposure_measurable ?_
  rw [W.integral]
  exact measure_ne_top_of_subset all_subset Interior.finite_M

public theorem exposure_tail {t : ℝ≥0∞} (ht : t ≠ 0) (hf : t ≠ ∞) :
    volume {c | t ≤ W.exposure c} ≤ volume attracting / t := by
  rw [← W.integral]
  exact meas_ge_le_lintegral_div W.exposure_measurable.aemeasurable ht hf

end Neighborhoods
end
end MandelbrotArea.Periods
