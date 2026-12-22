module

public import MandelbrotArea.QuadTransferEncounterPeakHalfABBridge
public import MandelbrotArea.FatouRecurrent
public import MandelbrotArea.SurgeryBarrierRoots

/-!
# Pass 48: A.E. Critical Recurrence → Half-A Unbounded Oscillation & Half-B Barrier-Product Divergence

This module connects `Renorm.Recurrence.Fatou.ae_recurrence` (`exceptional =ᵐ[volume] recurrentPart`)
to Pass 47's Half-A oscillation theorems and pairs `Surgery.Barrier.radial` with
`Sublevel.encounter` inside the same sublevel component `Sublevel.piece c (n + 1) B`:

- **Unconditional a.e. Half-A oscillation (no extra recurrence hypothesis!):**
  1. `ae_infiniteReturns_small_returns`: for a.e. `c : ℂ`, `InfiniteReturns c` implies
     `∀ ε > 0, ∃ᶠ i, ‖critical i c‖ < ε`.
  2. `ae_infiniteReturns_halfA_oscillation`: for a.e. `c : ℂ`, `InfiniteReturns c` together
     with `∃ η > 0, ∀ m, η ≤ ‖dyn c m‖` forces `‖dyn c n‖` to be **unbounded**
     (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`) while returning infinitely often to `‖dyn c n‖ ≤ C` along
     `Low c C n`.
  3. `infiniteReturns_halfA_bounded_dyn_null` (**unconditional zero-area theorem**):
     `volume {c : ℂ | InfiniteReturns c ∧ (∃ η > 0, ∀ m, η ≤ ‖dyn c m‖) ∧ (∃ M, ∀ n, ‖dyn c n‖ ≤ M)} = 0`.
  4. `ae_infiniteReturns_bounded_dyn_inf_zero`: for a.e. `c : ℂ`, `InfiniteReturns c` with
     bounded `‖dyn c n‖` must satisfy `inf_m ‖dyn c m‖ = 0` (Half B).
- **Half B (`inf_m ‖dyn c m‖ = 0`) inside `Sublevel.piece c (n + 1) B`:**
  5. `low_barrier_radial_product_unbounded_of_inf_dyn_zero_of_not_ample`: the finite
     `Surgery.Barrier.radial` product over `Surgery.Barrier.roots c (n + 1) B` diverges to `+∞`
     along `Low c C (n + 1)`.
  6. `low_piece_dual_witness_of_inf_dyn_zero_of_not_ample`: at every sufficiently large
     `Low c C (n + 1)` scale, `Sublevel.piece c (n + 1) B` simultaneously contains a
     `Surgery.Barrier.roots` hyperbolic center `(central V).val` (`period V ≤ n + 1`) and the
     `Sublevel.encounter` `center ∨ deep-record` witness `x`.
  7. `ae_infiniteReturns_not_ample_dichotomy_v5`: a.e. exhaustive Half-A/Half-B dichotomy
     combining unconditional a.e. Half-A unbounded oscillation with Half-B's dual sublevel witness
     and diverging radial barrier product.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence

/-- Unconditionally for almost every `c : ℂ`, `InfiniteReturns c` implies arbitrarily small
critical returns `∀ ε > 0, ∃ᶠ i, ‖critical i c‖ < ε`. -/
public theorem ae_infiniteReturns_small_returns :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < ε := by
  filter_upwards [eventuallyEqSet_iff.mp Fatou.ae_recurrence] with c hrec s
  exact (hrec.mp s.exceptional_mem).2.2.2

/-- Unconditionally for almost every `c : ℂ`, `InfiniteReturns c` combined with Half A
(`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`) forces `‖dyn c n‖` to oscillate infinitely often between
`> M` (for every `M : ℝ`) and `≤ C` (along `Low c C n`). -/
public theorem ae_infiniteReturns_halfA_oscillation :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
      (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) →
      (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, Low c C n ∧ ‖dyn c n‖ ≤ C) := by
  filter_upwards [ae_infiniteReturns_small_returns] with c hret s ⟨η, hη, hlower⟩
  exact halfA_dyn_unbounded_of_small_returns s hη hlower (hret s)

/-- **Unconditional planar zero-area theorem:** The set of `InfiniteReturns` parameters whose
critical-orbit derivative `‖dyn c n‖` is bounded both away from `0` and above has planar
Lebesgue measure zero. -/
public theorem infiniteReturns_halfA_bounded_dyn_null :
    volume {c : ℂ | InfiniteReturns c ∧
      (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∃ M : ℝ, ∀ n : ℕ, ‖dyn c n‖ ≤ M)} = 0 := by
  have h : ∀ᵐ c : ℂ ∂volume, ¬(InfiniteReturns c ∧
      (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∃ M : ℝ, ∀ n : ℕ, ‖dyn c n‖ ≤ M)) := by
    filter_upwards [ae_infiniteReturns_halfA_oscillation] with c hosc
    rintro ⟨s, hA, ⟨M, hM⟩⟩
    obtain ⟨n, hn⟩ := ((hosc s hA).1 M).exists
    exact hn.not_ge (hM n)
  simpa only [not_not] using ae_iff.mp h

/-- Unconditionally for almost every `c : ℂ`, any `InfiniteReturns` parameter with bounded
`‖dyn c n‖` must fall in Half B (`inf_m ‖dyn c m‖ = 0`). -/
public theorem ae_infiniteReturns_bounded_dyn_inf_zero :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
      (∃ M : ℝ, ∀ n : ℕ, ‖dyn c n‖ ≤ M) →
      ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
  filter_upwards [ae_infiniteReturns_halfA_oscillation] with c hosc s ⟨M, hM⟩ η hη
  by_contra hall
  push Not at hall
  obtain ⟨n, hn⟩ := ((hosc s ⟨η, hη, hall⟩).1 M).exists
  exact hn.not_ge (hM n)

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)` (`1 ≤ C`), for any `B > 0`,
the `Surgery.Barrier.radial` product over `Surgery.Barrier.roots c (n + 1) B` diverges to
`+∞`. -/
public theorem low_barrier_radial_product_unbounded_of_inf_dyn_zero
    {c : ℂ} {C B M : ℝ} (s : InfiniteReturns c) (hC : 1 ≤ C) (hB : 0 < B)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      M < ∏ V ∈ Surgery.Barrier.roots c (n + 1) B,
        Surgery.Barrier.price (Surgery.Barrier.ratio c (n + 1) B V) ^ ((n + 1) / period V) := by
  let K : ℝ := max 1 (M + 1)
  have hK : 0 < K := by positivity
  let ε : ℝ := min B (B / K)
  have hε : 0 < ε := lt_min hB (div_pos hB hK)
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf] with n hdyn hlow
  have hltε : ‖dyn c (n + 1)‖ < ε := hdyn hlow
  have hltB : ‖dyn c (n + 1)‖ < B := lt_of_lt_of_le hltε (min_le_left _ _)
  have hltBK : ‖dyn c (n + 1)‖ < B / K := lt_of_lt_of_le hltε (min_le_right _ _)
  have hrad := Surgery.Barrier.radial s.exceptional_mem.2 (Nat.succ_pos n) hltB
  have hdn_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (s.nonzero (n + 1))
  have hKM : M < K := lt_of_lt_of_le (by linarith) (le_max_right 1 (M + 1))
  have hK_lt : K < B / ‖dyn c (n + 1)‖ := by
    rw [lt_div_iff₀ hdn_pos]
    have h1 := (lt_div_iff₀ hK).mp hltBK
    linarith
  have hB_le : B / ‖dyn c (n + 1)‖ ≤
      ∏ V ∈ Surgery.Barrier.roots c (n + 1) B,
        Surgery.Barrier.price (Surgery.Barrier.ratio c (n + 1) B V) ^ ((n + 1) / period V) := by
    rwa [div_le_iff₀ hdn_pos]
  exact hKM.trans (hK_lt.trans_le hB_le)

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** At every sufficiently large `Low c C (n + 1)` scale
(`1 ≤ C`, `1 ≤ B`), the single sublevel component `Sublevel.piece c (n + 1) B` simultaneously
contains:
1. a hyperbolic center `(central V).val` from `Surgery.Barrier.roots c (n + 1) B` with
   `period V ≤ n + 1` and `0 < Surgery.Barrier.ratio c (n + 1) B V`; and
2. the `Sublevel.encounter` witness `x ∈ Sublevel.piece c (n + 1) B` (`i < n`) which is either
   a zero `dyn x (n + 1) = 0` or a deep record return
   `2000 * (2 * B + 1) * ‖critical n x‖ < B * ‖critical j x‖` for all `j < n`. -/
public theorem low_piece_dual_witness_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C B : ℝ} (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      (∃ V : ↑components, V ∈ Surgery.Barrier.roots c (n + 1) B ∧
        period V ≤ n + 1 ∧ (central V).val ∈ Sublevel.piece c (n + 1) B ∧
        0 < Surgery.Barrier.ratio c (n + 1) B V) ∧
      (∃ x ∈ Sublevel.piece c (n + 1) B, ∃ i < n,
        ‖dyn x (n + 1)‖ < B ∧
        (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
        ‖dyn x (i + 1)‖ ≤ 16000 * (2 * B + 1) ∧
        (dyn x (n + 1) = 0 ∨
          (0 < ‖dyn x n‖ ∧
            ∀ j < n, 2000 * (2 * B + 1) * ‖critical n x‖ < B * ‖critical j x‖))) := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hA : 0 < B / 32 := by positivity
  filter_upwards [
    low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample s.exceptional_mem.2 hnot hC hB hinf,
    low_sublevel_center_or_deep_record_of_inf_dyn_zero_of_not_ample hnot hinf hC hA]
    with n hne henc hlow
  constructor
  · obtain ⟨V, hV⟩ := hne hlow
    obtain ⟨hper, hmem⟩ := Surgery.Barrier.mem_roots.mp hV
    exact ⟨V, hV, hper, hmem, Surgery.Barrier.ratio_pos s.exceptional_mem.2 hV⟩
  · have h32 : 32 * (B / 32) = B := by ring
    have h64 : 64 * (B / 32) + 1 = 2 * B + 1 := by ring
    have hx := henc hlow
    rwa [h32, h64] at hx

/-- **A.E. Exhaustive Dichotomy (v5)** on `InfiniteReturns c ∧ ¬Ample c`:
For almost every `c : ℂ`, `InfiniteReturns c ∧ ¬Ample c` splits into:
- **Half A (unconditional wild oscillation):** `∃ η > 0`, `∀ m, η ≤ ‖dyn c m‖`, `‖dyn c n‖`
  is unbounded (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`) while returning infinitely often to `Low c C n`
  (`‖dyn c n‖ ≤ C`), with strict disjointness `‖critical n c‖ < η / (2 * C) → ¬Low c C n`.
- **Half B (`inf_m ‖dyn c m‖ = 0`):** along `Low c C (n + 1)` (`1 ≤ C`), the radial barrier
  product over `Surgery.Barrier.roots c (n + 1) B` diverges to `+∞`, and
  `Sublevel.piece c (n + 1) B` (`1 ≤ B`) contains both a `Barrier.roots` hyperbolic center and
  the `Sublevel.encounter` `center ∨ deep-record` witness. -/
public theorem ae_infiniteReturns_not_ample_dichotomy_v5 :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → ¬Ample c →
      (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
        (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
        (∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, Low c C n ∧ ‖dyn c n‖ ≤ C) ∧
        (∀ C : ℝ, 0 < C → ∀ n : ℕ, ‖critical n c‖ < η / (2 * C) →
          C < ‖dyn c n‖ ∧ ¬Low c C n)) ∨
      ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
        (∀ C B : ℝ, 1 ≤ C → 1 ≤ B →
          (∀ M : ℝ, ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
            M < ∏ V ∈ Surgery.Barrier.roots c (n + 1) B,
              Surgery.Barrier.price (Surgery.Barrier.ratio c (n + 1) B V) ^ ((n + 1) / period V)) ∧
          (∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
            (∃ V : ↑components, V ∈ Surgery.Barrier.roots c (n + 1) B ∧
              period V ≤ n + 1 ∧ (central V).val ∈ Sublevel.piece c (n + 1) B ∧
              0 < Surgery.Barrier.ratio c (n + 1) B V) ∧
            (∃ x ∈ Sublevel.piece c (n + 1) B, ∃ i < n,
              ‖dyn x (n + 1)‖ < B ∧
              (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
              ‖dyn x (i + 1)‖ ≤ 16000 * (2 * B + 1) ∧
              (dyn x (n + 1) = 0 ∨
                (0 < ‖dyn x n‖ ∧
                  ∀ j < n, 2000 * (2 * B + 1) * ‖critical n x‖ < B * ‖critical j x‖)))))) := by
  filter_upwards [ae_infiniteReturns_halfA_oscillation] with c hosc s hnot
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · obtain ⟨η, hη, hlower⟩ := hA
    obtain ⟨hunb, hlow_freq⟩ := hosc s ⟨η, hη, hlower⟩
    exact Or.inl ⟨η, hη, hlower, hunb, hlow_freq,
      fun C hC n hsm ↦ halfA_not_low_of_small_critical hC hlower hsm⟩
  · have hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    exact Or.inr ⟨hinf, fun C B hC hB ↦
      ⟨fun M ↦ low_barrier_radial_product_unbounded_of_inf_dyn_zero s hC
          (lt_of_lt_of_le zero_lt_one hB) hinf,
       low_piece_dual_witness_of_inf_dyn_zero_of_not_ample s hnot hC hB hinf⟩⟩

end
end MandelbrotArea.Periods
