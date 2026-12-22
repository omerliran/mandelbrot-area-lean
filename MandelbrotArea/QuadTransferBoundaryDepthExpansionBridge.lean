module

public import MandelbrotArea.QuadTransferResponsePinchBridge
public import MandelbrotArea.SummableLevels

/-!
# Pass 59: Pointwise `¬Expanding`, `Depth.cost` Polynomial & 7/8-Record Caps, and `interior M` Derivative/Cancellation Structure

This module combines Pass 49 and Pass 56–58 with prebuilt `SummableLevels`,
`SummableTransversality`, and `CollisionGrowth` (prebuilt `.olean` imports only):

1. **Pointwise non-expansion & non-regularity (no `a.e.`, no `¬Ample c`):**
   - `infiniteReturns_not_expanding`: upgrades `SummableTransversality.ae_no_expansion` to every
     `InfiniteReturns c` pointwise (`¬Expanding c`).
   - `infiniteReturns_not_regular`: every `InfiniteReturns c` satisfies `¬SummableOrbit.Regular c`.
2. **Unconditional `SummableOrbit.Depth` caps (`SummableLevels.Depth.cost` + `Optimal.returns` + Pass 56):**
   - `infiniteReturns_depth_poly_cap`: for every `InfiniteReturns c`, `n : ℕ`, and
     `SummableOrbit.Depth c n d`, `d ^ 8 ≤ 8192 * ((n : ℝ) + 2) ^ 3`.
   - `infiniteReturns_depth_at_seven_eighths_record_cap`: at every 7/8-record closest return
     (`∀ i < n, (8 / 7) * ‖critical n c‖ ≤ ‖critical i c‖`), any `SummableOrbit.Depth c n d`
     obeys `d ^ 8 < 229376`.
3. **`interior M` vs `frontier M` parameter-derivative structure (`CenterCount.interior_cap`):**
   - `infiniteReturns_frontier_of_unbounded_deriv`: unbounded `‖deriv (critical j) c‖` forces
     `c ∈ frontier M`.
   - `infiniteReturns_interior_response_linear_lower`: if `ball c R ⊆ M` (`0 < R`), then
     `(n : ℝ) / (1 + 4 / R) ≤ ∑ i ∈ Finset.range n, SummableOrbit.response c i`.
   - `infiniteReturns_frontier_or_bounded_deriv`: unconditional pointwise dichotomy between
     `c ∈ frontier M` and `∃ B > 0, ∀ j, ‖deriv (critical j) c‖ ≤ B`.
   - `infiniteReturns_halfA_interior_sum_inv_dyn_frequently_small`: on Half A
     (`∀ m, η ≤ ‖dyn c m‖`) with `c ∈ interior M`, Pass 49's pointwise unbounded `‖dyn c n‖`
     forces `∀ ε > 0, ∃ᶠ n, ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ < ε`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Clear

/-- **Pointwise non-expansion on `InfiniteReturns c` (no `a.e.` null set, no `¬Ample c`):** -/
public theorem infiniteReturns_not_expanding {c : ℂ} (s : InfiniteReturns c) :
    ¬Expanding c := fun hexp ↦ (divergence s).1 (expanding_data hexp).2

/-- **Pointwise non-regularity on `InfiniteReturns c`:** -/
public theorem infiniteReturns_not_regular {c : ℂ} (s : InfiniteReturns c) :
    ¬SummableOrbit.Regular c := fun hreg ↦ (divergence s).1 hreg.converges

/-- **Unconditional polynomial cap on `SummableOrbit.Depth c n d`:**
For every `InfiniteReturns c`, `n : ℕ`, and `d : ℝ` with `SummableOrbit.Depth c n d`,
`d ^ 8 ≤ 8192 * ((n : ℝ) + 2) ^ 3`. -/
public theorem infiniteReturns_depth_poly_cap {c : ℂ} {n : ℕ} {d : ℝ}
    (s : InfiniteReturns c) (hd : SummableOrbit.Depth c n d) :
    d ^ 8 ≤ 8192 * ((n : ℝ) + 2) ^ (3 : ℕ) := by
  have hcost : d ^ 8 ≤ 8192 * ‖(dyn c (n + 1))⁻¹‖ :=
    SummableOrbit.Depth.cost hd (s.nonzero (n + 1))
  have hopt : ‖(dyn c (n + 1))⁻¹‖ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ Optimal.exponent :=
    Optimal.returns s (n + 1)
  have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hopt
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : ((n : ℝ) + 2) ^ Optimal.exponent ≤ ((n : ℝ) + 2) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase Optimal.exponent_lt.le
  have h3 : ((n : ℝ) + 2) ^ (3 : ℝ) = ((n : ℝ) + 2) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hinv_le : ‖(dyn c (n + 1))⁻¹‖ ≤ ((n : ℝ) + 2) ^ (3 : ℕ) := hopt.trans (hrpow.trans_eq h3)
  exact hcost.trans (mul_le_mul_of_nonneg_left hinv_le (by norm_num))

/-- **Unconditional constant cap on `SummableOrbit.Depth c n d` at every 7/8-record return:**
If `InfiniteReturns c`, `∀ i < n, (8 / 7) * ‖critical n c‖ ≤ ‖critical i c‖`, and
`SummableOrbit.Depth c n d`, then `d ^ 8 < 229376`. -/
public theorem infiniteReturns_depth_at_seven_eighths_record_cap {c : ℂ} {n : ℕ} {d : ℝ}
    (s : InfiniteReturns c)
    (hrec : ∀ i < n, (8 / 7) * ‖critical n c‖ ≤ ‖critical i c‖)
    (hd : SummableOrbit.Depth c n d) :
    d ^ 8 < 229376 := by
  have hcost : d ^ 8 ≤ 8192 * ‖(dyn c (n + 1))⁻¹‖ :=
    SummableOrbit.Depth.cost hd (s.nonzero (n + 1))
  have hdyn_gt : 1 / 28 < ‖dyn c (n + 1)‖ := dyn_succ_gt_of_seven_eighths_record s hrec
  have hinv_lt : ‖(dyn c (n + 1))⁻¹‖ < 28 := by
    rw [norm_inv]
    have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 28) hdyn_gt
    norm_num at h
    exact h
  linarith

/-- **Unbounded parameter derivatives force `c ∈ frontier M`:** -/
public theorem infiniteReturns_frontier_of_unbounded_deriv {c : ℂ}
    (s : InfiniteReturns c) (hunb : ∀ B : ℝ, ∃ j : ℕ, B < ‖deriv (critical j) c‖) :
    c ∈ frontier M := by
  refine ⟨subset_closure s.exceptional_mem.1, fun hint ↦ ?_⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hint
  have hsub : ball c R ⊆ M := hball.trans interior_subset
  obtain ⟨j, hj⟩ := hunb (4 / R)
  exact (CenterCount.interior_cap hsub hR j).not_gt hj

/-- **Linear lower bound on the response sum inside `interior M`:** -/
public theorem infiniteReturns_interior_response_linear_lower {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : ball c R ⊆ M) (n : ℕ) :
    (n : ℝ) / (1 + 4 / R) ≤ ∑ i ∈ Finset.range n, SummableOrbit.response c i := by
  have hterm : ∀ i ∈ Finset.range n, (1 + 4 / R)⁻¹ ≤ SummableOrbit.response c i := by
    intro i _
    rw [SummableOrbit.response]
    have hcap := CenterCount.interior_cap hball hR i
    exact inv_anti₀ (by positivity) (by linarith)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← div_eq_mul_inv] at hsum
  exact hsum

/-- **Unconditional pointwise `frontier M` vs uniformly-bounded parameter derivative dichotomy:** -/
public theorem infiniteReturns_frontier_or_bounded_deriv {c : ℂ} (s : InfiniteReturns c) :
    c ∈ frontier M ∨ ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ‖deriv (critical j) c‖ ≤ B := by
  by_cases hint : c ∈ interior M
  · right
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hint
    exact ⟨4 / R, by positivity, CenterCount.interior_cap (hball.trans interior_subset) hR⟩
  · exact Or.inl ⟨subset_closure s.exceptional_mem.1, hint⟩

/-- **Half A + `interior M` forces asymptotic cancellation of `∑ (dyn c i)⁻¹`:**
On Half A (`∀ m, η ≤ ‖dyn c m‖`), if `c ∈ interior M`, then for every `ε > 0`, there are
infinitely many `n : ℕ` with `‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ < ε`. -/
public theorem infiniteReturns_halfA_interior_sum_inv_dyn_frequently_small {c : ℂ} {η ε : ℝ}
    (s : InfiniteReturns c) (hη : 0 < η) (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖)
    (hint : c ∈ interior M) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ < ε := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hint
  have hsub : ball c R ⊆ M := hball.trans interior_subset
  have hunb : ∃ᶠ n : ℕ in atTop, (4 / R) / ε < ‖dyn c n‖ :=
    (infiniteReturns_halfA_oscillation_pointwise s hη hlower).1 ((4 / R) / ε)
  refine hunb.mono fun n hgt ↦ ?_
  have hd_ne : dyn c n ≠ 0 := s.nonzero n
  have hd_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr hd_ne
  have hratio : ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ =
      ‖deriv (critical n) c‖ / ‖dyn c n‖ := by
    rw [← norm_div, ratio_up_to hd_ne]
  rw [hratio, div_lt_iff₀ hd_pos]
  have hcap : ‖deriv (critical n) c‖ ≤ 4 / R := CenterCount.interior_cap hsub hR n
  have hmul : 4 / R < ε * ‖dyn c n‖ := by
    have := mul_lt_mul_of_pos_left hgt hε
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  linarith

end
end MandelbrotArea.Periods
