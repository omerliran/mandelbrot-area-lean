module

public import MandelbrotArea.QuadTransferBoundaryDepthExpansionBridge
public import MandelbrotArea.Targets

/-!
# Pass 60: Exact `remainingBoundary` + `hidden` Decomposition of `{c : ℂ | Renorm.InfiniteReturns c}`

This module combines Pass 59 (`QuadTransferBoundaryDepthExpansionBridge`) with prebuilt
`Split` and `Targets` (prebuilt `.olean` imports only):

1. **Exact a.e. & measure decomposition of `InfiniteReturns` (unconditional):**
   - `infiniteReturns_ae_frontier_or_hidden`:
     `{c | InfiniteReturns c} =ᵐ[volume] {c | InfiniteReturns c ∧ c ∈ frontier M} ∪ {c | InfiniteReturns c ∧ c ∈ hidden}`.
   - `infiniteReturns_interior_ae_hidden`:
     `volume {c | InfiniteReturns c ∧ c ∈ interior M ∧ c ∉ hidden} = 0` (up to a null set,
     every interior `InfiniteReturns` parameter lies in the open queer-component set `hidden`).
   - `infiniteReturns_frontier_ae_remainingBoundary`:
     `volume {c | InfiniteReturns c ∧ c ∈ frontier M} = volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary}`
     (so up to a null set, every boundary `InfiniteReturns` parameter obeys
     `c ∈ frontier M ∧ c ∈ residual ∧ Controlled c ∧ SlowRate c`).
   - `infiniteReturns_volume_eq_frontier_add_hidden`:
     `volume {c | InfiniteReturns c} = volume {c | InfiniteReturns c ∧ c ∈ frontier M} + volume {c | InfiniteReturns c ∧ c ∈ hidden}`.
   - `infiniteReturns_volume_eq_remainingBoundary_add_hidden`:
     `volume {c | InfiniteReturns c} = volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary} + volume {c | InfiniteReturns c ∧ c ∈ hidden}`.
2. **Pointwise structure on `hidden` (unconditional):**
   - `infiniteReturns_hidden_uniform_deriv_and_response`: for every `c ∈ hidden`, there exists
     `R > 0` with `ball c R ⊆ hidden` such that `∀ j, ‖deriv (critical j) c‖ ≤ 4 / R` and
     `∀ n, (n : ℝ) / (1 + 4 / R) ≤ ∑ i ∈ Finset.range n, SummableOrbit.response c i`.
3. **Exact zero-area equivalence & criterion (strictly honest):**
   - `infiniteReturns_null_iff_remainingBoundary_and_hidden_null`:
     `volume {c | InfiniteReturns c} = 0 ↔ volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0 ∧ volume {c | InfiniteReturns c ∧ c ∈ hidden} = 0`.
   - `infiniteReturns_null_of_remainingBoundary_and_no_hidden`:
     if `volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0` and `hidden = ∅`,
     then `volume {c | InfiniteReturns c} = 0`.

Unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

/-- **Unconditional a.e. split of `InfiniteReturns` into `frontier M` and `hidden`:** -/
public theorem infiniteReturns_ae_frontier_or_hidden :
    {c : ℂ | InfiniteReturns c} =ᵐ[volume]
      {c : ℂ | InfiniteReturns c ∧ c ∈ frontier M} ∪ {c : ℂ | InfiniteReturns c ∧ c ∈ hidden} := by
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp split_ae] with c hsplit
  constructor
  · intro s
    rcases hsplit.mp s.exceptional_mem with hfr | hint
    · exact Or.inl ⟨s, hfr⟩
    · exact Or.inr ⟨s, hidden_eq.symm ▸ hint⟩
  · rintro (⟨s, _⟩ | ⟨s, _⟩) <;> exact s

/-- **Up to a null set, every interior `InfiniteReturns` parameter lies in `hidden`:** -/
public theorem infiniteReturns_interior_ae_hidden :
    volume {c : ℂ | InfiniteReturns c ∧ c ∈ interior M ∧ c ∉ hidden} = 0 := by
  rw [← measure_empty (μ := (volume : Measure ℂ))]
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp split_ae] with c hsplit
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨s, hint, hnh⟩
  rcases hsplit.mp s.exceptional_mem with hfr | hi
  · exact hfr.2 hint
  · exact hnh (hidden_eq.symm ▸ hi)

/-- **Unconditional a.e. upgrade of the frontier piece to `remainingBoundary`:** -/
public theorem infiniteReturns_frontier_ae_remainingBoundary :
    volume {c : ℂ | InfiniteReturns c ∧ c ∈ frontier M} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} := by
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual, controlled_ae]
    with c hres hctrl
  constructor
  · rintro ⟨s, hfr⟩
    have he := frontier_subset hfr
    have ctrl := hctrl he.1
    exact ⟨s, hfr, hres.mp he, ctrl, slowRate_of_controlled ctrl⟩
  · rintro ⟨s, hrem⟩
    exact ⟨s, hrem.1⟩

/-- **Unconditional exact measure split `InfiniteReturns = frontier M + hidden`:** -/
public theorem infiniteReturns_volume_eq_frontier_add_hidden :
    volume {c : ℂ | InfiniteReturns c} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ frontier M} +
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden} := by
  have hsplit := measure_inter_add_sdiff (μ := volume) {c : ℂ | InfiniteReturns c} hidden_open.measurableSet
  have hdiff : volume ({c : ℂ | InfiniteReturns c} \ hidden) =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ frontier M} := by
    apply measure_congr
    rw [eventuallyEqSet_iff]
    filter_upwards [eventuallyEqSet_iff.mp split_ae] with c hs
    constructor
    · rintro ⟨s, hnh⟩
      rcases hs.mp s.exceptional_mem with hfr | hi
      · exact ⟨s, hfr⟩
      · exact absurd (hidden_eq.symm ▸ hi) hnh
    · rintro ⟨s, hfr⟩
      exact ⟨s, fun hh ↦ hfr.2 hh.1⟩
  rw [← hsplit, hdiff, add_comm]
  rfl

/-- **Unconditional exact measure split `InfiniteReturns = remainingBoundary + hidden`:** -/
public theorem infiniteReturns_volume_eq_remainingBoundary_add_hidden :
    volume {c : ℂ | InfiniteReturns c} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} +
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden} := by
  rw [infiniteReturns_volume_eq_frontier_add_hidden, infiniteReturns_frontier_ae_remainingBoundary]

/-- **Unconditional uniform parameter-derivative cap and linear response lower bound on `hidden`:** -/
public theorem infiniteReturns_hidden_uniform_deriv_and_response {c : ℂ} (hh : c ∈ hidden) :
    ∃ R : ℝ, 0 < R ∧ ball c R ⊆ hidden ∧
      (∀ j : ℕ, ‖deriv (critical j) c‖ ≤ 4 / R) ∧
      (∀ n : ℕ, (n : ℝ) / (1 + 4 / R) ≤ ∑ i ∈ Finset.range n, SummableOrbit.response c i) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hidden_open c hh
  have hsubM : ball c R ⊆ M := hball.trans (fun _ hx ↦ interior_subset hx.1)
  exact ⟨R, hR, hball, CenterCount.interior_cap hsubM hR,
    infiniteReturns_interior_response_linear_lower hR hsubM⟩

/-- **Unconditional exact zero-area equivalence via `remainingBoundary` and `hidden`:** -/
public theorem infiniteReturns_null_iff_remainingBoundary_and_hidden_null :
    volume {c : ℂ | InfiniteReturns c} = 0 ↔
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0 ∧
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden} = 0 := by
  rw [infiniteReturns_volume_eq_remainingBoundary_add_hidden, add_eq_zero]

/-- **Conditional zero-area criterion via `remainingBoundary` and no queer components (`hidden = ∅`):** -/
public theorem infiniteReturns_null_of_remainingBoundary_and_no_hidden
    (hrem : volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0)
    (hno : hidden = ∅) :
    volume {c : ℂ | InfiniteReturns c} = 0 := by
  rw [infiniteReturns_null_iff_remainingBoundary_and_hidden_null]
  refine ⟨hrem, ?_⟩
  have hemp : {c : ℂ | InfiniteReturns c ∧ c ∈ hidden} = ∅ := by
    ext c
    simp [hno]
  rw [hemp, measure_empty]

end
end MandelbrotArea.Periods
