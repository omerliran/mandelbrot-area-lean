module

public import MandelbrotArea.Towers
public import MandelbrotArea.Slope
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Positivity

/-!
# Periods are constant on the connected components

Transport arbitrary nonnegative weights from periods to individual
components, and then to the prescribed neighborhoods.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace MandelbrotArea.Periods
noncomputable section

private lemma has_period (U : ↑components) : ∃ q : ℕ, U.val ⊆ layer q := by
  have sub : U.val ⊆ ⋃ q, layer q := by
    rw [union_layer,show (⋃ q, test q) = attracting from rfl,← components_cover]
    exact subset_iUnion (fun V : ↑components ↦ V.val) U
  have conn : IsPreconnected U.val := by
    obtain ⟨x,_,e⟩ := U.property
    rw [← e]
    exact isPreconnected_connectedComponentIn
  obtain ⟨c,hc⟩ := component_nonempty U.property
  obtain ⟨q,hq⟩ := mem_iUnion.mp (sub hc)
  let others := ⋃ i : ℕ, ⋃ _ : i ≠ q, layer i
  have op : IsOpen others := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ isOpen_layer i
  have dis : Disjoint (layer q) others := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,ne,h⟩ := mem_iUnion₂.mp hy
    exact disjoint_left.mp (layer_disjoint ne) h hx
  refine ⟨q,conn.subset_left_of_subset_union (isOpen_layer q) op dis ?_ ⟨c,hc,hq⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
  by_cases e : i = q
  · exact Or.inl (e ▸ hi)
  · exact Or.inr (mem_iUnion₂.mpr ⟨i,e,hi⟩)

/-- The exact period of a connected attracting component. -/
public def period (U : ↑components) : ℕ := Classical.choose (has_period U)

public lemma period_spec (U : ↑components) : U.val ⊆ layer (period U) :=
  Classical.choose_spec (has_period U)

public lemma period_pos (U : ↑components) : 0 < period U := by
  obtain ⟨c,hc⟩ := component_nonempty U.property
  obtain ⟨p,hp⟩ := mem_test.mp (period_spec U hc).1
  exact hp.pos

private lemma layer_component_area (q : ℕ) :
    volume (layer q) = ∑' U : ↑components, if period U = q then volume U.val else 0 := by
  let s (U : ↑components) := U.val ∩ layer q
  have un : (⋃ U, s U) = layer q := by
    unfold s
    rw [← iUnion_inter, components_cover]
    exact inter_eq_self_of_subset_right fun _ h ↦ mem_iUnion.mpr ⟨q,h.1⟩
  have dis : Pairwise (Function.onFun Disjoint s) := fun U V h ↦
    (components_disjoint U.property V.property (fun e ↦ h (Subtype.ext e))).mono
      inter_subset_left inter_subset_left
  have e := measure_iUnion (μ := volume) dis
    (fun U ↦ (component_open U.property).measurableSet.inter (layer_measurable q))
  rw [un] at e
  rw [e]
  apply tsum_congr
  intro U
  by_cases h : period U = q
  · have he : s U = U.val := inter_eq_self_of_subset_left (h ▸ period_spec U)
    simp only [he,ite_eq_left h]
  · have he : s U = ∅ := disjoint_iff_inter_eq_empty.mp
      ((layer_disjoint h).mono_left (period_spec U))
    simp [he,h]

public theorem weighted_components (f : ℕ → ℝ≥0∞) :
    ∑' U : ↑components, f (period U) * volume U.val = ∑' q, f q * volume (layer q) := by
  simp only [layer_component_area,← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro U
  simp only [mul_ite,mul_zero,tsum_ite_eq']

namespace Neighborhoods

variable (W : Neighborhoods)

public theorem weighted_integral (f : ℕ → ℝ≥0∞) :
    ∫⁻ c, ∑' U : ↑components, f (period U) * W.weight U c ∂volume =
      ∑' q, f q * volume (layer q) := by
  rw [lintegral_tsum (f := fun U c ↦ f (period U) * W.weight U c)
      (fun U ↦ (measurable_const.mul (W.weight_measurable U)).aemeasurable),
    ← weighted_components]
  apply tsum_congr
  intro U
  rw [lintegral_const_mul _ (W.weight_measurable U)]
  unfold weight
  rw [lintegral_indicator (W.measurable U),setLIntegral_const,ENNReal.div_mul_cancel
    (W.pos U) (W.finite U)]

public theorem weighted_ae {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q)
    (sm : Summable (fun q ↦ area q * f q)) :
    ∀ᵐ c : ℂ ∂volume, ∀ U : ℕ → ↑components, Function.Injective U →
      (∀ n, c ∈ W.region (U n)) →
      Summable (fun n ↦ f (period (U n)) * (volume.real (U n).val / volume.real (W.region (U n)))) := by
  let g (U : ↑components) (c : ℂ) := ENNReal.ofReal (f (period U)) * W.weight U c
  have m (U) : Measurable (g U) := measurable_const.mul (W.weight_measurable U)
  have e : ∫⁻ c, ∑' U, g U c ∂volume = ENNReal.ofReal (∑' q, area q * f q) := by
    unfold g
    rw [W.weighted_integral (fun q ↦ ENNReal.ofReal (f q)),
      ENNReal.ofReal_tsum_of_nonneg (fun q ↦ mul_nonneg (area_nonneg _) (hf q)) sm]
    apply tsum_congr
    intro q
    have fin := measure_ne_top_of_subset
      (show layer q ⊆ M from sdiff_subset.trans (test_subset q)) Interior.finite_M
    rw [mul_comm (area q), ENNReal.ofReal_mul (hf q),area,measureReal_def,
      ENNReal.ofReal_toReal fin]
  filter_upwards [ae_lt_top (Measurable.tsum m) (by rw [e]; finiteness)] with c h U inj hit
  have s := (ENNReal.summable_toReal (f := fun V ↦ g V c) h.ne).comp_injective inj
  apply s.congr
  intro n
  simp only [Function.comp_apply,g,weight,indicator_of_mem (hit n), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hf _), ENNReal.toReal_div,measureReal_def]

end Neighborhoods
end
end MandelbrotArea.Periods
