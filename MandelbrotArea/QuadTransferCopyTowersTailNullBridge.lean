module

public import MandelbrotArea.QuadTransferYoccozAvilaMoreiraBridge
public import MandelbrotArea.CopyTowers
public import MandelbrotArea.Quasiconformal

/-!
# Pass 76: Bounded-Geometry Copy-Tower Nullity, A.E. Tower-Level Divergence, and Countable Tuning Tail-Invariance on `InfiniteReturns`

This module combines Pass 75 (`QuadTransferYoccozAvilaMoreiraBridge`), `CopyTowers` / `Towers`
(`Neighborhoods`), and `Quasiconformal` using only prebuilt `.olean` imports:

1. **Bounded-geometry and bounded-level copy-tower nullity (unconditional):**
   - `infiniteReturns_bounded_geometry_tower_null`: for any `W : Neighborhoods`, the locus of
     `InfiniteReturns` parameters lying in an injective sequence of hyperbolic-component neighborhoods
     `W.region (U n)` with uniform area-ratio lower bound `η * volume.real (W.region (U n)) ≤ volume.real (U n).val`
     has `volume = 0`.
   - `infiniteReturns_bounded_level_tower_null`: for any `W : Neighborhoods`, the locus of
     `InfiniteReturns` parameters carrying a `W.Tower c` with eventually bounded return levels
     `K j ≤ B` has `volume = 0`.
   - `infiniteReturns_ae_tower_level_tendsto_atTop`: for any `W : Neighborhoods`, for almost every
     `c : ℂ`, every `T : W.Tower c` and every level sequence `K` with `∀ j, W.Level (T.component j) (K j)`
     satisfies both `Summable (fun j ↦ 1 / (K j) ^ 4)` and `Tendsto K atTop atTop`.
2. **Countable tuning tail-invariance (formalizing Lusin-(N) prefix invariance for null classes):**
   - `null_iUnion_of_countable_nullPreserving`: if `volume S = 0` and `τ : ι → ℂ → ℂ` is a
     countable family of maps satisfying `Quasiconformal.NullPreservingOn (τ i) (U i)` with `S ⊆ U i`,
     then `volume (⋃ i : ι, τ i '' S) = 0`.
   - `infiniteReturns_tail_class_null_of_countable_tuning`: any `InfiniteReturns` subset contained
     in `⋃ i : ι, τ i '' S` for a null class `S` and countable null-preserving tuning maps `τ i`
     has `volume = 0`.
   - `nullPreservingOn_foldr_comp`: any finite word `L : List (ℂ → ℂ)` of null-preserving
     self-maps of `U` has null-preserving composition `L.foldr (· ∘ ·) id`.

Honest status: Theorems 1, 2, 4, and 5 are unconditional zero-area theorems for those explicit
classes / tail-closures; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Neighborhoods Quasiconformal

/-- **Unconditional zero-area theorem for bounded-geometry hyperbolic-component towers on `InfiniteReturns`:** -/
public theorem infiniteReturns_bounded_geometry_tower_null (W : Neighborhoods) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ (U : ℕ → ↑components) (η : ℝ),
        Function.Injective U ∧ 0 < η ∧ (∀ n, c ∈ W.region (U n)) ∧
        ∀ᶠ n : ℕ in atTop, η * volume.real (W.region (U n)) ≤ volume.real (U n).val} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) W.linear_null
  obtain ⟨_, U, η, hinj, hη, hhit, hgeom⟩ := h
  refine ⟨U, η⁻¹, hinj, inv_pos.mpr hη, hhit, ?_⟩
  filter_upwards [hgeom] with n hn
  have h1 : volume.real (W.region (U n)) ≤ η⁻¹ * volume.real (U n).val := by
    rw [inv_mul_eq_div, le_div_iff₀ hη, mul_comm]
    exact hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc volume.real (W.region (U n))
      ≤ η⁻¹ * volume.real (U n).val := h1
    _ = η⁻¹ * 1 * volume.real (U n).val := by ring
    _ ≤ η⁻¹ * ((n : ℝ) + 1) * volume.real (U n).val := by
        gcongr

/-- **Unconditional zero-area theorem for bounded-level `W.Tower`s on `InfiniteReturns`:** -/
public theorem infiniteReturns_bounded_level_tower_null (W : Neighborhoods) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ (T : W.Tower c) (K : ℕ → ℝ) (B : ℝ),
        (∀ j, W.Level (T.component j) (K j)) ∧ 0 < B ∧
        ∀ᶠ j : ℕ in atTop, K j ≤ B} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) W.slow_towers_null
  obtain ⟨_, T, K, B, hL, hB, hle⟩ := h
  refine ⟨T, K, B ^ 4, hL, pow_pos hB 4, ?_⟩
  filter_upwards [hle] with j hj
  have hK0 : 0 ≤ K j := zero_le_one.trans (hL j).one_le
  have hpow : K j ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hK0 hj 4
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith [pow_pos hB 4]

/-- **Unconditional a.e. tower-level summability and divergence `K j → ∞` along every `W.Tower c`:** -/
public theorem infiniteReturns_ae_tower_level_tendsto_atTop (W : Neighborhoods) :
    ∀ᵐ c : ℂ ∂volume, ∀ (T : W.Tower c) (K : ℕ → ℝ),
      (∀ j, W.Level (T.component j) (K j)) →
        Summable (fun j ↦ 1 / (K j) ^ 4) ∧ Tendsto K atTop atTop := by
  filter_upwards [W.inverse_fourth_ae] with c hc T K hL
  have hsum : Summable (fun j ↦ 1 / (K j) ^ 4) := hc T K hL
  refine ⟨hsum, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  let M₀ : ℝ := max B 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h0 : Tendsto (fun j ↦ 1 / (K j) ^ 4) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  filter_upwards [h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / M₀ ^ 4 by positivity))] with j hj
  have hK_pos : 0 < K j := zero_lt_one.trans_le (hL j).one_le
  have hlt : M₀ ^ 4 < K j ^ 4 := by
    rw [one_div, one_div, inv_lt_inv₀ (pow_pos hK_pos 4) (pow_pos hM₀ 4)] at hj
    exact hj
  have hM_le : M₀ ≤ K j := by
    by_contra hgt
    push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt hK_pos.le (by norm_num : 4 ≠ 0)
    linarith
  exact (le_max_left B 1).trans hM_le

/-- **Countable tail-invariance of planar Lebesgue nullity under null-preserving maps (Lusin condition (N)):** -/
public theorem null_iUnion_of_countable_nullPreserving {ι : Type*} [Countable ι]
    {S : Set ℂ} {U : ι → Set ℂ} {τ : ι → ℂ → ℂ}
    (hS : volume S = 0) (hSU : ∀ i, S ⊆ U i)
    (hτ : ∀ i, NullPreservingOn (τ i) (U i)) :
    volume (⋃ i : ι, τ i '' S) = 0 :=
  measure_iUnion_null fun i ↦ hτ i S (hSU i) hS

/-- **Countable tuning tail-closure of any null class inside `InfiniteReturns` has planar measure zero:** -/
public theorem infiniteReturns_tail_class_null_of_countable_tuning {ι : Type*} [Countable ι]
    {S : Set ℂ} {U : ι → Set ℂ} {τ : ι → ℂ → ℂ}
    (hS : volume S = 0) (hSU : ∀ i, S ⊆ U i)
    (hτ : ∀ i, NullPreservingOn (τ i) (U i)) :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ i : ι, c ∈ τ i '' S} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_)
    (null_iUnion_of_countable_nullPreserving hS hSU hτ)
  obtain ⟨_, i, hi⟩ := hc
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- **Finite-word composition of null-preserving self-maps preserves Lusin's condition (N):** -/
public theorem nullPreservingOn_foldr_comp {U : Set ℂ} (L : List (ℂ → ℂ))
    (hmap : ∀ f ∈ L, MapsTo f U U)
    (hnull : ∀ f ∈ L, NullPreservingOn f U) :
    MapsTo (L.foldr (· ∘ ·) id) U U ∧ NullPreservingOn (L.foldr (· ∘ ·) id) U := by
  induction L with
  | nil =>
    exact ⟨mapsTo_id U, NullPreservingOn.id U⟩
  | cons f fs ih =>
    have hmap_f : MapsTo f U U := hmap f List.mem_cons_self
    have hnull_f : NullPreservingOn f U := hnull f List.mem_cons_self
    obtain ⟨hmap_fs, hnull_fs⟩ := ih
      (fun g hg ↦ hmap g (List.mem_cons_of_mem f hg))
      (fun g hg ↦ hnull g (List.mem_cons_of_mem f hg))
    exact ⟨hmap_f.comp hmap_fs, hnull_f.comp hnull_fs hmap_fs⟩

end
end MandelbrotArea.Periods
