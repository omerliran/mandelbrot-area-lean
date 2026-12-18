module

public import MandelbrotArea.Targets
public import MandelbrotArea.NonrecurrentNull
public import MandelbrotArea.AreaDisks
public import MandelbrotArea.InfiniteReturns
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Unified null-set reduction of the exceptional Mandelbrot locus

Combines all verified zero-area eliminations on exceptional = M \ attracting:
- neutral periodic orbits (via residual / Neutral.neutral_null),
- uncontrolled and super-slow-rate parameters (via Rate.controlled_ae),
- nonrecurrent Julia parameters (NonrecurrentNull.nonrecurrent_null) and
  shielded parameters (ShieldCriterion.criterion),
- exponentially expanding critical orbits (SummableTransversality.ae_no_expansion), and
- ample center-coverage parameters (AreaDisks.ample_null).

This isolates the remaining core exceptional locus and splits its nullity
into the infinitely renormalizable branch (InfiniteReturns) and the at-most
finitely renormalizable branch (¬ InfiniteReturns).
-/

open Set Filter MeasureTheory Metric
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The exceptional locus after removing every verified Lebesgue-null subfamily. -/
@[expose] public def coreExceptional : Set ℂ :=
  {c | c ∈ exceptional ∧ c ∈ residual ∧ Controlled c ∧ SlowRate c ∧
       ¬ Renorm.Recurrence.Nonrecurrent c ∧ ¬ Expanding c ∧ ¬ Ample c}

/-- Combining ShieldCriterion.criterion with NonrecurrentNull.nonrecurrent_null:
parameters in M whose critical orbit stays δ-bounded away from 0 with an
escaping point within A * δ^2 of c form a Lebesgue-null set. -/
public theorem shielded_null :
    ∃ A : ℝ, 0 < A ∧
      volume {c : ℂ | c ∈ M ∧ ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ ‖critical i c‖) ∧
        ∃ z, dist z c ≤ A * δ ^ 2 ∧ z ∉ Renorm.Julia.body c} = 0 := by
  obtain ⟨A, hA, hcrit⟩ := Renorm.Recurrence.criterion
  refine ⟨A, hA, measure_mono_null ?_ Renorm.Recurrence.nonrecurrent_null⟩
  rintro c ⟨hcM, δ, hδ, hdist, z, hzc, hzesc⟩
  exact (hcrit c hcM δ hδ hdist).mpr ⟨z, hzc, hzesc⟩

/-- Almost every exceptional parameter lies in coreExceptional. -/
public theorem exceptional_ae_core : exceptional =ᵐ[volume] coreExceptional := by
  have hnonrec : ∀ᵐ c : ℂ ∂volume, ¬ Renorm.Recurrence.Nonrecurrent c :=
    ae_iff.mpr (by simpa using Renorm.Recurrence.nonrecurrent_null)
  have hample : ∀ᵐ c : ℂ ∂volume, c ∈ M → ¬ Ample c := by
    have h0 : volume {c : ℂ | c ∈ M ∧ Ample c} = 0 := ample_null
    rw [ae_iff]
    simpa [not_imp_not] using h0
  have hexp : ∀ᵐ c : ℂ ∂volume, c ∈ exceptional → ¬ Expanding c := by
    have h := SummableOrbit.ae_no_expansion
    rw [ae_restrict_iff' exceptional_measurable] at h
    exact h
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual, controlled_ae,
    hnonrec, hample, hexp] with c hres hctrl hnr hamp hex
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.1⟩
  have ctrl := hctrl hc.1
  exact ⟨hc, hres.mp hc, ctrl, slowRate_of_controlled ctrl, hnr, hex hc, hamp hc.1⟩

/-- Removing all verified null subfamilies preserves the planar measure of exceptional. -/
public theorem exceptional_eq_core : volume exceptional = volume coreExceptional :=
  measure_congr exceptional_ae_core

/-- Removing all verified null subfamilies preserves the planar measure of frontier M. -/
public theorem boundary_eq_coreBoundary :
    volume (frontier M) = volume (frontier M ∩ coreExceptional) := by
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core] with c hc
  exact ⟨fun hf ↦ ⟨hf, hc.mp (frontier_subset hf)⟩, fun h ↦ h.1⟩

/-- Exact reduction of |exceptional| = 0 to its infinitely renormalizable and
at-most finitely renormalizable core branches. -/
public theorem exceptional_null_split :
    volume exceptional = 0 ↔
      volume (coreExceptional ∩ {c | Renorm.InfiniteReturns c}) = 0 ∧
      volume (coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c}) = 0 := by
  rw [exceptional_eq_core]
  constructor
  · intro h0
    exact ⟨measure_mono_null inter_subset_left h0, measure_mono_null inter_subset_left h0⟩
  · rintro ⟨hinf, hfin⟩
    have hsub : coreExceptional ⊆
        (coreExceptional ∩ {c | Renorm.InfiniteReturns c}) ∪
        (coreExceptional ∩ {c | ¬ Renorm.InfiniteReturns c}) := by
      intro c hc
      by_cases hi : Renorm.InfiniteReturns c
      · exact Or.inl ⟨hc, hi⟩
      · exact Or.inr ⟨hc, hi⟩
    exact measure_mono_null hsub (measure_union_null hinf hfin)

end
end MandelbrotArea.Periods
