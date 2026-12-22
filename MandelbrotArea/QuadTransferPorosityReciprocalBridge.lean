module

public import MandelbrotArea.QuadTransferCoreBoundaryHiddenBridge

/-!
# Pass 71: Porosity Exclusion on `hidden`, Unified Complement-Hole Nullity, Nonporous `remainingBoundary` Reduction, and Explicit Reciprocal-Witness Zero-Area Criteria

This module builds on Pass 70 (`QuadTransferCoreBoundaryHiddenBridge`), `InfiniteReturnsNullCriteria`,
and `ReciprocalAmple` using only prebuilt `.olean` imports:

1. **Exact porosity dichotomy between `hidden` and `remainingBoundary` (unconditional):**
   - `hidden_not_porousIn_exceptional`: every `c ∈ hidden` satisfies `¬PorousIn exceptional c`
     (since `hidden` is open and contained in `exceptional`, proving rigorously that porosity-based
     nullity acts exclusively on `remainingBoundary`, never on `hidden`).
   - `infiniteReturns_remainingBoundary_nonporous_reduction`: exact measure equality
     `volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary} = volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional ∧ ¬PorousIn exceptional c}`.
   - `infiniteReturns_complement_hole_null`: unified unconditional zero-area theorem for parameters
     admitting arbitrarily small closed balls `closedBall w r ⊆ attracting ∪ Mᶜ` at bounded relative
     distance (strictly unifying and generalizing both `infiniteReturns_attracting_hole_null` and
     `infiniteReturns_escaping_hole_null`, including alternating attracting/escaping scales).
2. **Three explicit unconditional zero-area criteria from `ReturnJet.Reciprocal`:**
   - `infiniteReturns_reciprocal_variation_null`: unconditional `volume = 0` for the
     `sqDisplacement` variation witness locus.
   - `infiniteReturns_reciprocal_phase_power_null`: unconditional `volume = 0` for the
     `variation (phase a) * power` witness locus.
   - `infiniteReturns_reciprocal_real_center_null`: unconditional `volume = 0` for complex
     parameters approximated by real hyperbolic centers `t : ℝ` with `2 * power t c z n ≤ B ^ 2`
     (eliminating `variation (phase t)` completely via `Reciprocal.real_witness`).

Honest status: Theorems 3–6 are unconditional zero-area theorems for those explicit sub-loci;
unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity

/-- **Every `c ∈ hidden` is nonporous in `exceptional` (porosity acts exclusively on `remainingBoundary`):** -/
public theorem hidden_not_porousIn_exceptional {c : ℂ} (hh : c ∈ hidden) :
    ¬PorousIn exceptional c := by
  have hopen : IsOpen hidden := isOpen_interior.sdiff isClosed_closure
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hopen c hh
  rintro ⟨C, hC, hpor⟩
  have hδ : 0 < R / (C + 1) := by positivity
  obtain ⟨w, r, hr, hrδ, hcw, hdisj⟩ := hpor (R / (C + 1)) hδ
  have hw_ball : w ∈ ball c R := by
    rw [mem_ball, dist_comm]
    have h1 : C * r ≤ C * (R / (C + 1)) := mul_le_mul_of_nonneg_left hrδ hC.le
    have h2 : C * (R / (C + 1)) < R := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C + 1)]
      nlinarith
    linarith
  have hw_hid : w ∈ hidden := hball hw_ball
  have hw_exc : w ∈ exceptional := ⟨interior_subset hw_hid.1, fun ha ↦ hw_hid.2 (subset_closure ha)⟩
  exact Set.disjoint_left.mp hdisj (mem_closedBall_self hr.le) hw_exc

/-- **Exact measure-preserving reduction of `remainingBoundary` to its core nonporous subset:** -/
public theorem infiniteReturns_remainingBoundary_nonporous_reduction :
    volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional ∧
        ¬PorousIn exceptional c} := by
  have hpor : ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → ¬PorousIn exceptional c := by
    have h0 : volume {c : ℂ | InfiniteReturns c ∧ PorousIn exceptional c} = 0 :=
      infiniteReturns_porous_null
    rw [ae_iff]
    simpa [not_imp_not] using h0
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core, hpor] with c hc hnp
  exact ⟨fun ⟨s, hr⟩ ↦ ⟨s, hr, hc.mp s.exceptional_mem, hnp s⟩, fun ⟨s, hr, _, _⟩ ↦ ⟨s, hr⟩⟩

/-- **Unified complement-hole nullity (strictly generalizing both attracting-hole and escaping-hole nullity, including alternating scales):** -/
public theorem infiniteReturns_complement_hole_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ dist c w ≤ C * r ∧
          closedBall w r ⊆ attracting ∪ Mᶜ} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_porous_null
  obtain ⟨s, C, hC, hhole⟩ := h
  refine ⟨s, C, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨w, r, hr, hrδ, hcw, hsub⟩ := hhole δ hδ
  refine ⟨w, r, hr, hrδ, hcw, Set.disjoint_left.mpr fun z hz hze ↦ ?_⟩
  rcases hsub hz with ha | hnotM
  · exact hze.2 ha
  · exact hnotM hze.1

/-- **Unconditional zero-area criterion from `ReturnJet.Reciprocal` (`sqDisplacement` variation branch):** -/
public theorem infiniteReturns_reciprocal_variation_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ B : ℝ, 0 < B ∧
        ∃ᶠ n : ℕ in atTop, ∃ a z : ℂ,
          FirstHit a n ∧ ReturnJet.Reciprocal.ends a c z n ≤ B ∧
          2 * ReturnJet.Reciprocal.variation (ReturnJet.Reciprocal.sqDisplacement a c z n) n ≤ B} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) ample_null
  obtain ⟨s, B, hB, hfreq⟩ := h
  refine ⟨s.exceptional_mem.1, ReturnJet.Reciprocal.from_witnesses hB (hfreq.mono ?_)⟩
  rintro n ⟨a, z, hfh, hends, hvar⟩
  exact ⟨a, z, hfh, hends, Or.inl hvar⟩

/-- **Unconditional zero-area criterion from `ReturnJet.Reciprocal` (`phase`-variation × `power` branch):** -/
public theorem infiniteReturns_reciprocal_phase_power_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ B : ℝ, 0 < B ∧
        ∃ᶠ n : ℕ in atTop, ∃ a z : ℂ,
          FirstHit a n ∧ ReturnJet.Reciprocal.ends a c z n ≤ B ∧
          2 * ReturnJet.Reciprocal.variation (ReturnJet.Reciprocal.phase a) n *
            ReturnJet.Reciprocal.power a c z n ≤ B ^ 2} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) ample_null
  obtain ⟨s, B, hB, hfreq⟩ := h
  refine ⟨s.exceptional_mem.1, ReturnJet.Reciprocal.from_witnesses hB (hfreq.mono ?_)⟩
  rintro n ⟨a, z, hfh, hends, hpow⟩
  exact ⟨a, z, hfh, hends, Or.inr hpow⟩

/-- **Unconditional zero-area criterion for complex parameters approximated by real hyperbolic centers `t : ℝ` (eliminating `variation (phase t)`):** -/
public theorem infiniteReturns_reciprocal_real_center_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ B : ℝ, 0 < B ∧
        ∃ᶠ n : ℕ in atTop, ∃ (t : ℝ) (z : ℂ),
          FirstHit (t : ℂ) n ∧ ReturnJet.Reciprocal.ends (t : ℂ) c z n ≤ B ∧
          2 * ReturnJet.Reciprocal.power (t : ℂ) c z n ≤ B ^ 2} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) ample_null
  obtain ⟨s, B, hB, hfreq⟩ := h
  refine ⟨s.exceptional_mem.1, ReturnJet.Reciprocal.from_witnesses hB (hfreq.mono ?_)⟩
  rintro n ⟨t, z, hfh, hends, hpow⟩
  exact ⟨(t : ℂ), z, ReturnJet.Reciprocal.real_witness hfh hends hpow⟩

end
end MandelbrotArea.Periods
