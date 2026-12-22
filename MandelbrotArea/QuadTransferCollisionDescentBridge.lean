module

public import MandelbrotArea.QuadTransferClearanceContractionBridge
public import MandelbrotArea.CriticalCloseness
public import MandelbrotArea.PushPeakCoverage

/-!
# Pass 55: Iterated Critical-Orbit Collision Descent, Record-Minimum Jumps, and Enclosure/Peak Bridges

This module iterates Pass 54's unconditional pointwise critical-orbit collision
(`exists_earlier_close_to_critical_of_small_dyn_succ`) using only prebuilt `.olean` modules
(`QuadTransferClearanceContractionBridge`, `CriticalCloseness`, `PushPeakCoverage`):

1. **Unconditional parameter floor (no `¬Ample c`):**
   - `infiniteReturns_dyn_one_gt_and_norm_gt`: every `InfiniteReturns c` satisfies
     `1 / 28 < ‖dyn c 1‖` and `1 / 56 < ‖c‖` (immediate from Pass 54 at `n = 0`).
2. **Unconditional derivative-ratio collision & iterated descent chain (no `¬Ample c`):**
   - `exists_earlier_dyn_ratio_of_small_dyn_succ`: whenever `‖dyn c (n + 1)‖ ≤ 1 / 28`,
     there exists `i < n` with `‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78`,
     `‖critical i c‖ * ‖dyn c n‖ < 1 / 32`, and `16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`.
   - `small_dyn_descent_chain`: by strong induction on `n`, every `n` with
     `‖dyn c (n + 1)‖ ≤ 1 / 28` initiates a strictly decreasing chain `m : ℕ → ℕ` of length
     `s ≥ 1` (`m 0 = n`, `m (j + 1) < m j`) obeying the collision and derivative-ratio
     inequalities at every step `j < s`, terminating at `1 / 28 < ‖dyn c (m s + 1)‖` with
     `(4 / 7) * ‖dyn c (m (s - 1))‖ < ‖dyn c (m s)‖`.
3. **Unconditional `CriticalCloseness.enclosure` × contraction cap (no `¬Ample c`):**
   - `enclosure_vs_contraction_cap`: for every `InfiniteReturns c`, `n`, and `R > 0` with
     `∀ i < n, R ≤ ‖critical i c - critical n c‖` and `‖dyn c (n + 1)‖ ≤ 1 / 28`,
     `R * ‖dyn c n‖ < 1 / 78` and `R < 4 * dist c (critical n c) * ‖dyn c n‖ + 2 / 39`.
4. **Unconditional Half-B strict record minima & derivative jumps (no `¬Ample c`):**
   - `infiniteReturns_halfB_strict_record_minima`: on Half B (`inf_m ‖dyn c m‖ = 0`), for
     every `A > 0`, there are infinitely many `n` with `‖dyn c (n + 1)‖ ≤ A` and
     `∀ j ≤ n, ‖dyn c (n + 1)‖ < ‖dyn c j‖`.
   - `record_min_dyn_jump_of_small`: at every record minimum `n + 1` with
     `‖dyn c (n + 1)‖ ≤ 1 / 28`, there exists `i < n` with
     `16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`,
     `32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 < ‖dyn c i‖`, and
     `16 * ‖dyn c (n + 1)‖ ^ 2 < ‖dyn c i‖`.
5. **Half-B unified record-minimum jump + dynamical cancellation + `PushPeakCoverage.obstruction`:**
   - `halfB_record_min_jump_cancellation_peak_of_not_ample`: combines all three along infinitely
     many strict record minima on Half B ∧ `¬Ample c`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Clear

/-- **Unconditional parameter floor on `InfiniteReturns c`:**
Every `InfiniteReturns c` satisfies `1 / 28 < ‖dyn c 1‖` and `1 / 56 < ‖c‖`. -/
public theorem infiniteReturns_dyn_one_gt_and_norm_gt {c : ℂ} (s : InfiniteReturns c) :
    1 / 28 < ‖dyn c 1‖ ∧ 1 / 56 < ‖c‖ := by
  have h1 : 1 / 28 < ‖dyn c 1‖ := by
    by_contra hle
    push Not at hle
    have ⟨hpos, _⟩ := exists_earlier_close_to_critical_of_small_dyn_succ (n := 0) s hle
    exact (Nat.lt_irrefl 0) hpos
  have heq : ‖dyn c 1‖ = 2 * ‖c‖ := by
    have hsucc := dyn_succ c 0
    have hd0 : dyn c 0 = 1 := rfl
    have hc0 : critical 0 c = c := rfl
    rw [hsucc, hd0, hc0, mul_one, norm_mul, Complex.norm_ofNat]
  exact ⟨h1, by linarith⟩

/-- **Unconditional derivative-ratio collision at small `‖dyn c (n + 1)‖`:**
For every `InfiniteReturns c` and `n : ℕ`, if `‖dyn c (n + 1)‖ ≤ 1 / 28`, then `0 < n` and
there exists `i < n` with `‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78`,
`‖critical i c‖ * ‖dyn c n‖ < 1 / 32`, and `16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`. -/
public theorem exists_earlier_dyn_ratio_of_small_dyn_succ {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    0 < n ∧ ∃ i < n,
      ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧
      ‖critical i c‖ * ‖dyn c n‖ < 1 / 32 ∧
      16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ := by
  obtain ⟨hn, i, hi, hdiff, hcrit⟩ := exists_earlier_close_to_critical_of_small_dyn_succ s hsmall
  have hdi_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (s.nonzero i)
  have hsucc_i : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  have hratio : 16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ := by
    have hmul : (‖critical i c‖ * ‖dyn c n‖) * (32 * ‖dyn c i‖) < (1 / 32) * (32 * ‖dyn c i‖) :=
      mul_lt_mul_of_pos_right hcrit (by positivity)
    rw [hsucc_i]
    linarith
  exact ⟨hn, i, hi, hdiff, hcrit, hratio⟩

/-- **Unconditional well-founded collision descent chain (no `¬Ample c`):**
For every `InfiniteReturns c` and every `n : ℕ` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, there exist
`s ≥ 1` and `m : ℕ → ℕ` with `m 0 = n` such that:
- for all `j < s`, `m (j + 1) < m j`, `‖dyn c (m j + 1)‖ ≤ 1 / 28`,
  `‖critical (m (j + 1)) c - critical (m j) c‖ * ‖dyn c (m j)‖ < 1 / 78`, and
  `16 * ‖dyn c (m (j + 1) + 1)‖ * ‖dyn c (m j)‖ < ‖dyn c (m (j + 1))‖`;
- at the terminal index `s`, `1 / 28 < ‖dyn c (m s + 1)‖` and
  `(4 / 7) * ‖dyn c (m (s - 1))‖ < ‖dyn c (m s)‖`. -/
public theorem small_dyn_descent_chain {c : ℂ} (s : InfiniteReturns c) :
    ∀ n : ℕ, ‖dyn c (n + 1)‖ ≤ 1 / 28 →
      ∃ (len : ℕ) (m : ℕ → ℕ), 0 < len ∧ m 0 = n ∧
        (∀ j < len, m (j + 1) < m j ∧
          ‖dyn c (m j + 1)‖ ≤ 1 / 28 ∧
          ‖critical (m (j + 1)) c - critical (m j) c‖ * ‖dyn c (m j)‖ < 1 / 78 ∧
          16 * ‖dyn c (m (j + 1) + 1)‖ * ‖dyn c (m j)‖ < ‖dyn c (m (j + 1))‖) ∧
        1 / 28 < ‖dyn c (m len + 1)‖ ∧
        (4 / 7) * ‖dyn c (m (len - 1))‖ < ‖dyn c (m len)‖ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hsmall
    obtain ⟨_, i, hi, hdiff, _, hratio⟩ := exists_earlier_dyn_ratio_of_small_dyn_succ s hsmall
    by_cases hi_small : ‖dyn c (i + 1)‖ ≤ 1 / 28
    · obtain ⟨len', m', hlen', hm'0, hstep', hterm', hjump'⟩ := ih i hi hi_small
      refine ⟨len' + 1, fun k ↦ match k with | 0 => n | k + 1 => m' k,
        Nat.succ_pos len', rfl, ?_, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          dsimp only
          rw [hm'0]
          exact ⟨hi, hsmall, hdiff, hratio⟩
        | succ j =>
          exact hstep' j (Nat.lt_of_succ_lt_succ hj)
      · exact hterm'
      · cases len' with
        | zero => exact (Nat.lt_irrefl 0 hlen').elim
        | succ l => exact hjump'
    · push Not at hi_small
      have hdn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
      have hjump : (4 / 7) * ‖dyn c n‖ < ‖dyn c i‖ := by
        have h1 : (4 / 7) * ‖dyn c n‖ < 16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ := by nlinarith
        exact h1.trans hratio
      refine ⟨1, fun k ↦ match k with | 0 => n | _ + 1 => i, Nat.one_pos, rfl, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        exact ⟨hi, hsmall, hdiff, hratio⟩
      · exact hi_small
      · exact hjump

/-- **Unconditional `CriticalCloseness.enclosure` × Pass 54 contraction cap:**
For every `InfiniteReturns c`, `n : ℕ`, and `R > 0` with
`∀ i < n, R ≤ ‖critical i c - critical n c‖` and `‖dyn c (n + 1)‖ ≤ 1 / 28`,
`R * ‖dyn c n‖ < 1 / 78` and `R < 4 * dist c (critical n c) * ‖dyn c n‖ + 2 / 39`. -/
public theorem enclosure_vs_contraction_cap {c : ℂ} {n : ℕ} {R : ℝ}
    (s : InfiniteReturns c) (hR : 0 < R)
    (hsep : ∀ i < n, R ≤ ‖critical i c - critical n c‖)
    (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    R * ‖dyn c n‖ < 1 / 78 ∧ R < 4 * dist c (critical n c) * ‖dyn c n‖ + 2 / 39 := by
  have hcap := clear_lift_margin_lt_of_small_dyn_succ s hR hsep hsmall
  have ⟨hn, _⟩ := exists_earlier_close_to_critical_of_small_dyn_succ s hsmall
  have hsep_dist : ∀ i < n, R ≤ dist (critical i c) (critical n c) := by
    intro i hi
    rw [dist_eq_norm]
    exact hsep i hi
  have henc := Visits.enclosure s hn hR (critical_eq n c).symm hsep_dist
  have hmul_eq : mulAt c c n = dyn c n := rfl
  rw [hmul_eq] at henc
  exact ⟨hcap, by linarith⟩

/-- **Unconditional Half-B strict record minima of `‖dyn c ·‖`:**
On `InfiniteReturns c ∧ ∀ η > 0, ∃ m, ‖dyn c m‖ < η`, for every `A > 0`, there are
infinitely many `n : ℕ` with `‖dyn c (n + 1)‖ ≤ A` and `∀ j ≤ n, ‖dyn c (n + 1)‖ < ‖dyn c j‖`. -/
public theorem infiniteReturns_halfB_strict_record_minima {c : ℂ} {A : ℝ}
    (s : InfiniteReturns c) (hA : 0 < A)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ A ∧ ∀ j ≤ n, ‖dyn c (n + 1)‖ < ‖dyn c j‖ := by
  rw [Filter.frequently_atTop]
  intro N
  let S : Finset ℝ := (Finset.range (N + 1)).image (fun i ↦ ‖dyn c i‖)
  have hSne : S.Nonempty := ⟨‖dyn c 0‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  have hSpos : 0 < S.min' hSne := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact norm_pos_iff.mpr (s.nonzero i)
  let η : ℝ := min A (S.min' hSne)
  have hη : 0 < η := lt_min hA hSpos
  have hex : ∃ m : ℕ, ‖dyn c m‖ < η := hinf η hη
  let m₀ : ℕ := Nat.find hex
  have hm₀ : ‖dyn c m₀‖ < η := Nat.find_spec hex
  have hm₀_min : ∀ j < m₀, η ≤ ‖dyn c j‖ := by
    intro j hj
    exact not_lt.mp (Nat.find_min hex hj)
  have hm₀_gt : N < m₀ := by
    by_contra hle
    push Not at hle
    have hmem : ‖dyn c m₀‖ ∈ S :=
      Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
    have hmin : S.min' hSne ≤ ‖dyn c m₀‖ := Finset.min'_le S _ hmem
    have hηle : η ≤ S.min' hSne := min_le_right _ _
    linarith
  rcases Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le N) hm₀_gt)) with ⟨n, hn_eq⟩
  rw [hn_eq] at hm₀ hm₀_min hm₀_gt
  refine ⟨n, Nat.lt_succ_iff.mp hm₀_gt, (hm₀.trans_le (min_le_left _ _)).le, fun j hj ↦ ?_⟩
  exact hm₀.trans_le (hm₀_min j (Nat.lt_succ_of_le hj))

/-- **Unconditional record-minimum derivative jump (no `¬Ample c`):**
At every record minimum `n + 1` (`∀ j ≤ n, ‖dyn c (n + 1)‖ ≤ ‖dyn c j‖`) with
`‖dyn c (n + 1)‖ ≤ 1 / 28`, there exists `i < n` with:
- `16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`,
- `32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 < ‖dyn c i‖`, and
- `16 * ‖dyn c (n + 1)‖ ^ 2 < ‖dyn c i‖`. -/
public theorem record_min_dyn_jump_of_small {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28)
    (hrec : ∀ j ≤ n, ‖dyn c (n + 1)‖ ≤ ‖dyn c j‖) :
    0 < n ∧ ∃ i < n,
      16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
      32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 < ‖dyn c i‖ ∧
      16 * ‖dyn c (n + 1)‖ ^ 2 < ‖dyn c i‖ := by
  obtain ⟨hn, i, hi, _, _, hratio⟩ := exists_earlier_dyn_ratio_of_small_dyn_succ s hsmall
  have hdn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
  have hdn1_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (s.nonzero (n + 1))
  have hle_i1 : ‖dyn c (n + 1)‖ ≤ ‖dyn c (i + 1)‖ := hrec (i + 1) (Nat.succ_le_of_lt hi)
  have hle_n : ‖dyn c (n + 1)‖ ≤ ‖dyn c n‖ := hrec n le_rfl
  have hjump1 : 16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ := by nlinarith
  have hsucc_n : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  have hjump2 : 32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 < ‖dyn c i‖ := by
    have : 32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 = 16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ := by
      rw [hsucc_n]; ring
    linarith
  have hjump3 : 16 * ‖dyn c (n + 1)‖ ^ 2 < ‖dyn c i‖ := by nlinarith
  exact ⟨hn, i, hi, hjump1, hjump2, hjump3⟩

/-- **Half-B unified record-minimum jump + dynamical cancellation + `PushPeakCoverage.obstruction`:**
On `InfiniteReturns c ∧ (∀ η > 0, ∃ m, ‖dyn c m‖ < η) ∧ ¬Ample c`, for every `0 < A ≤ 1 / 28`,
infinitely many strict record minima `n + 1` with `‖dyn c (n + 1)‖ ≤ A` simultaneously satisfy:
1. the record-minimum derivative jump (`∃ i < n, 16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`),
2. pure critical-orbit dynamical cancellation on every separation `r > 0`, and
3. `Pushforward.obstruction` (`Peak c n P A' ε → ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 → clearance c n B → B ≤ 2 * expense A' n * ‖critical n c‖`). -/
public theorem halfB_record_min_jump_cancellation_peak_of_not_ample {c : ℂ} {A : ℝ}
    (s : InfiniteReturns c) (hA : 0 < A) (hA28 : A ≤ 1 / 28)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hnot : ¬Ample c) :
    ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ A ∧
      (∀ j ≤ n, ‖dyn c (n + 1)‖ < ‖dyn c j‖) ∧
      (0 < n ∧ ∃ i < n,
        16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
        32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 < ‖dyn c i‖) ∧
      (∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
        r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (weights c n) ^ 2) ∧
      (∀ P A' ε B, Pushforward.Peak c n P A' ε →
        ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 → clearance c n B →
          B ≤ 2 * Pushforward.expense A' n * ‖critical n c‖) := by
  have hrec := infiniteReturns_halfB_strict_record_minima s hA hinf
  have hall :
      ∀ᶠ n : ℕ in atTop,
        (‖dyn c (n + 1)‖ ≤ A → ∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
          r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
            4096 * ‖critical n c‖ * (weights c n) ^ 2) ∧
        (‖dyn c (n + 1)‖ ≤ A → ∀ P A' ε B, Pushforward.Peak c n P A' ε →
          ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 → clearance c n B →
            B ≤ 2 * Pushforward.expense A' n * ‖critical n c‖) := by
    filter_upwards
      [orbit_separation_cancellation_of_not_ample s hA hnot,
       Pushforward.obstruction s hA hnot] with n h1 h2
    exact ⟨h1, h2⟩
  refine (hrec.and_eventually hall).mono fun n ⟨⟨hdyn, hstrict⟩, h1, h2⟩ ↦ ?_
  obtain ⟨hn, i, hi, hj1, hj2, _⟩ :=
    record_min_dyn_jump_of_small s (hdyn.trans hA28) (fun j hj ↦ (hstrict j hj).le)
  exact ⟨hdyn, hstrict, ⟨hn, i, hi, hj1, hj2⟩, h1 hdyn, h2 hdyn⟩

end
end MandelbrotArea.Periods
