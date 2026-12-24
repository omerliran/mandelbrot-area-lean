module

public import MandelbrotArea.QuadTransferInteriorDeepReturnBridge
public import MandelbrotArea.QuadTransferSublevelRingsBridge
public import MandelbrotArea.DeepReturnNull
public import MandelbrotArea.ReciprocalAmple

/-!
# Pass 70: Core `remainingBoundary` / `hidden` Exact Measure Split, Interior Deep-Return Weights-Gap Null Locus, and Simultaneous Half-B `hidden` & `remainingBoundary` Obstruction Reductions

This module combines Pass 69 (`QuadTransferInteriorDeepReturnBridge`), Pass 46
(`QuadTransferSublevelRingsBridge`), `DeepReturnNull`, and `ReciprocalAmple` using only
prebuilt `.olean` imports:

1. **Exact core-exceptional `remainingBoundary` + `hidden` measure split (unconditional):**
   - `infiniteReturns_volume_eq_core_remainingBoundary_add_core_hidden`:
     `volume {c | InfiniteReturns c} = volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional} + volume {c | InfiniteReturns c ∧ c ∈ hidden ∧ c ∈ coreExceptional}`.
   - `infiniteReturns_null_iff_core_boundary_and_core_hidden_null`:
     `volume {c | InfiniteReturns c} = 0 ↔` both core branches have planar measure zero.
2. **Interior deep-return weights-gap obstruction & unconditional zero-area sub-locus:**
   - `interior_deep_return_nonAmple_weights_gap_obstruction`: combining Pass 69's universal
     `1 / (2 * ‖dyn c (n + 1)‖)` partial-sum lower bound with `nonAmple_deep_gap_obstruction`
     at index `n + 1`, on `ball c R ⊆ M` (`0 < R`) with `InfiniteReturns c ∧ ¬Ample c`,
     eventually every deep return `‖critical n c‖ < R / 16` with `‖dyn c (n + 2)‖ ≤ L` forces
     `r < 16384 * ‖critical (n + 1) c‖ * ‖dyn c (n + 1)‖ ^ 2 * (weights c (n + 1)) ^ 2`
     for every `r > 0` separating `critical (n + 1) c` from all earlier visits `i < n + 1`.
   - `infiniteReturns_interior_deep_return_weights_gap_null`: unconditional `volume = 0` for the
     contrapositive interior deep-return weights-gap sub-locus.
3. **Simultaneous Half-B `hidden` obstructions & `remainingBoundary` reduction:**
   - `core_hidden_halfB_simultaneous_obstructions`: every `Half B ∩ hidden ∩ coreExceptional`
     parameter simultaneously satisfies frequent `deriv (critical (n + 1)) c → 1` (Pass 69),
     all-scale `Sublevel.encounter` (Pass 46), eventual `¬DeepReturn` (`DeepReturnNull`),
     and `ReturnJet.Reciprocal.witness_obstruction` (`ReciprocalAmple`).
   - `core_remainingBoundary_synchronized_deep_and_reciprocal_reduction`: exact reduction of
     `volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0` to `coreExceptional`,
     `Ramified.Landing.Synchronized`, `¬DeepReturn`, and `ReturnJet.Reciprocal.witness_obstruction`.

Honest status: `infiniteReturns_interior_deep_return_weights_gap_null` is an unconditional
zero-area theorem for that sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity

/-- **Exact unconditional measure split of `InfiniteReturns` into `coreExceptional ∩ remainingBoundary` and `coreExceptional ∩ hidden`:** -/
public theorem infiniteReturns_volume_eq_core_remainingBoundary_add_core_hidden :
    volume {c : ℂ | InfiniteReturns c} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional} +
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden ∧ c ∈ coreExceptional} := by
  rw [infiniteReturns_volume_eq_remainingBoundary_add_hidden]
  have hrb : volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional} := by
    apply measure_congr
    rw [eventuallyEqSet_iff]
    filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core] with c hc
    exact ⟨fun ⟨s, hr⟩ ↦ ⟨s, hr, hc.mp s.exceptional_mem⟩, fun ⟨s, hr, _⟩ ↦ ⟨s, hr⟩⟩
  have hhd : volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden} =
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden ∧ c ∈ coreExceptional} := by
    apply measure_congr
    rw [eventuallyEqSet_iff]
    filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core] with c hc
    exact ⟨fun ⟨s, hh⟩ ↦ ⟨s, hh, hc.mp s.exceptional_mem⟩, fun ⟨s, hh, _⟩ ↦ ⟨s, hh⟩⟩
  rw [hrb, hhd]

/-- **Exact zero-area equivalence for the two core branches:** -/
public theorem infiniteReturns_null_iff_core_boundary_and_core_hidden_null :
    volume {c : ℂ | InfiniteReturns c} = 0 ↔
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional} = 0 ∧
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden ∧ c ∈ coreExceptional} = 0 := by
  rw [infiniteReturns_volume_eq_core_remainingBoundary_add_core_hidden, add_eq_zero]

/-- **Interior deep-return weights-gap obstruction on `¬Ample c` (combining Pass 69's `1 / (2 * ‖dyn c (n + 1)‖)` partial-sum lower bound with `nonAmple_deep_gap_obstruction`):** -/
public theorem interior_deep_return_nonAmple_weights_gap_obstruction {c : ℂ} {R L : ℝ}
    (s : InfiniteReturns c) (hna : ¬Ample c) (hR : 0 < R) (hball : ball c R ⊆ M) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop,
      ‖critical n c‖ < R / 16 → ‖dyn c (n + 2)‖ ≤ L →
        ∀ r : ℝ, 0 < r → (∀ i < n + 1, r ≤ dist (critical i c) (critical (n + 1) c)) →
          r < 16384 * ‖critical (n + 1) c‖ * ‖dyn c (n + 1)‖ ^ 2 * (weights c (n + 1)) ^ 2 := by
  have hobs := (tendsto_add_atTop_nat 1).eventually (nonAmple_deep_gap_obstruction s hna hL)
  filter_upwards [hobs] with n hn hdeep hbound r hr hgap
  have hgap_le := hn hbound r hr hgap
  have hsum_low := (interior_deep_return_deriv_and_sum_universal_pinch s hR hball hdeep).2.2.1
  have hd_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (s.nonzero (n + 1))
  have hsq_low : (1 / (2 * ‖dyn c (n + 1)‖)) ^ 2 <
      ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ^ 2 :=
    pow_lt_pow_left₀ hsum_low (by positivity) (by norm_num)
  have hr_mul : r * (1 / (2 * ‖dyn c (n + 1)‖)) ^ 2 <
      r * ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ^ 2 :=
    mul_lt_mul_of_pos_left hsq_low hr
  have hcomb : r * (1 / (2 * ‖dyn c (n + 1)‖)) ^ 2 <
      4096 * ‖critical (n + 1) c‖ * (weights c (n + 1)) ^ 2 :=
    lt_of_lt_of_le hr_mul hgap_le
  have h4pos : 0 < 4 * ‖dyn c (n + 1)‖ ^ 2 := by positivity
  have hlhs : r * (1 / (2 * ‖dyn c (n + 1)‖)) ^ 2 * (4 * ‖dyn c (n + 1)‖ ^ 2) = r := by
    field_simp [hd_pos.ne']
    ring
  have hmul := mul_lt_mul_of_pos_right hcomb h4pos
  rw [hlhs] at hmul
  linarith

/-- **Unconditional zero-area theorem for the interior deep-return weights-gap sub-locus:** -/
public theorem infiniteReturns_interior_deep_return_weights_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ R > 0, ball c R ⊆ M ∧ ∃ L > 0,
        ∃ᶠ n : ℕ in atTop,
          ‖critical n c‖ < R / 16 ∧ ‖dyn c (n + 2)‖ ≤ L ∧
          ∃ r > 0, (∀ i < n + 1, r ≤ dist (critical i c) (critical (n + 1) c)) ∧
            16384 * ‖critical (n + 1) c‖ * ‖dyn c (n + 1)‖ ^ 2 * (weights c (n + 1)) ^ 2 ≤ r} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  obtain ⟨s, R, hR, hball, L, hL, hfreq⟩ := hc
  refine ⟨s.exceptional_mem.1, ?_⟩
  by_contra hna
  have hobs := interior_deep_return_nonAmple_weights_gap_obstruction s hna hR hball hL
  obtain ⟨n, ⟨hdeep, hbound, r, hr, hgap, hle⟩, h1⟩ := (hfreq.and_eventually hobs).exists
  exact (h1 hdeep hbound r hr hgap).not_ge hle

/-- **Simultaneous structural obstructions on every `Half B ∩ hidden ∩ coreExceptional` parameter:** -/
public theorem core_hidden_halfB_simultaneous_obstructions {c : ℂ}
    (s : InfiniteReturns c) (hh : c ∈ hidden) (hcore : c ∈ coreExceptional)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ‖dyn c m‖ < ε) :
    (∀ ε > 0, ∀ δ > 0, ∃ᶠ n : ℕ in atTop,
      ‖critical n c‖ < δ ∧ ‖deriv (critical (n + 1)) c - 1‖ < ε) ∧
    (∀ A > 0, ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ A ∧ Sublevel.encounter c n (32 * A) (64 * A + 1)) ∧
    (∀ᶠ n : ℕ in atTop, ¬DeepReturn c n) ∧
    (∀ B > 0, ∀ᶠ n : ℕ in atTop, ∀ a z : ℂ,
      FirstHit a n → ReturnJet.Reciprocal.ends a c z n ≤ B →
        B < 2 * ReturnJet.Reciprocal.variation (ReturnJet.Reciprocal.sqDisplacement a c z n) n ∧
        B ^ 2 < 2 * ReturnJet.Reciprocal.variation (ReturnJet.Reciprocal.phase a) n *
          ReturnJet.Reciprocal.power a c z n) := by
  have hna : ¬Ample c := hcore.2.2.2.2.2.2
  refine ⟨fun ε hε δ hδ ↦ hidden_frequently_deriv_succ_close_to_one s hh hε hδ,
    fun A hA ↦ ?_, nonAmple_deep_return_obstruction hna,
    fun B hB ↦ ReturnJet.Reciprocal.witness_obstruction hna hB⟩
  have hfreq_small : ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A :=
    (infiniteReturns_halfB_strict_record_minima s hA hinf).mono fun _ h ↦ h.1
  exact (hfreq_small.and_eventually (eventually_sublevel_encounter_of_not_ample hA hna)).mono
    fun _ ⟨hle, henc⟩ ↦ ⟨hle, henc hle⟩

/-- **Exact reduction of the `remainingBoundary` branch of `InfiniteReturns` to `coreExceptional`, `Synchronized`, `¬DeepReturn`, and `ReturnJet.Reciprocal.witness_obstruction`:** -/
public theorem core_remainingBoundary_synchronized_deep_and_reciprocal_reduction :
    ∃ A : ℝ, 0 < A ∧
      (volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional ∧
          Ramified.Landing.Synchronized c A ∧
          (∀ᶠ n : ℕ in atTop, ¬DeepReturn c n) ∧
          (∀ B > 0, ∀ᶠ n : ℕ in atTop, ∀ a z : ℂ,
            FirstHit a n → ReturnJet.Reciprocal.ends a c z n ≤ B →
              B < 2 * ReturnJet.Reciprocal.variation (ReturnJet.Reciprocal.sqDisplacement a c z n) n ∧
              B ^ 2 < 2 * ReturnJet.Reciprocal.variation (ReturnJet.Reciprocal.phase a) n *
                ReturnJet.Reciprocal.power a c z n)} = 0) := by
  obtain ⟨A, hA, hsync⟩ := Ramified.Landing.FullPull.Gap.RigidReturn.Factor.synchronized
  refine ⟨A, hA, ?_⟩
  constructor
  · intro h0
    refine measure_mono_null ?_ h0
    rintro c ⟨s, hr, _⟩
    exact ⟨s, hr⟩
  · intro h0
    have hrb_eq : volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} =
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional} := by
      apply measure_congr
      rw [eventuallyEqSet_iff]
      filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core] with c hc
      exact ⟨fun ⟨s, hr⟩ ↦ ⟨s, hr, hc.mp s.exceptional_mem⟩, fun ⟨s, hr, _⟩ ↦ ⟨s, hr⟩⟩
    rw [hrb_eq]
    refine measure_mono_null (fun c ⟨s, hr, hcore⟩ ↦ ?_) h0
    have hna : ¬Ample c := hcore.2.2.2.2.2.2
    exact ⟨s, hr, hcore, hsync c s hna, nonAmple_deep_return_obstruction hna,
      fun B hB ↦ ReturnJet.Reciprocal.witness_obstruction hna hB⟩

end
end MandelbrotArea.Periods
