module

public import MandelbrotArea.QuadTransferTargetModulusBridge
public import MandelbrotArea.YoccozPuzzle

/-!
# Pass 75: Dynamical `YoccozPuzzle` Critical Recurrence, Avila–Moreira Lemmas B.4–B.5 Parapuzzle Pipeline on `InfiniteReturns`, and Master `NR_∞ / NR_0` + `hidden` Assembly

This module combines Pass 74 (`QuadTransferTargetModulusBridge`), `YoccozPuzzle`,
`PuzzleSystem`, and `ConformalModulus` using only prebuilt `.olean` imports:

1. **Unconditional dynamical `YoccozPuzzle` recurrence on `InfiniteReturns`:**
   - `yoccoz_critical_orbit_returns_to_piece`: for every `InfiniteReturns c` with `Julia.Shrinking c`,
     any unit-circle `angles : Finset ℂ`, `R > 0`, and depth `n` with `0 ∈ yoccozCut c angles R n`,
     infinitely many `m : ℕ` satisfy `critical m c ∈ yoccozPiece c angles R n 0`, and
     `0 ∈ returnDomain (quad c) (yoccozPiece c angles R n 0)`.
   - `yoccoz_critical_piece_controls`: `yoccozPiece c angles R n 0 ⊆ equipotentialDomain c (R / 2 ^ n)`,
     `volume (yoccozPiece c angles R n 0) ≠ ⊤`, and `body c ⊆ equipotentialDomain c R`.
2. **Complete Avila–Moreira Lemmas B.4 + B.5 + Theorem B.1 pipeline on `InfiniteReturns`:**
   - `infiniteReturns_parapuzzle_linear_modulus_uniform_density_null`: from linear modulus growth
     `δ * n - B ≤ m n`, exponential loss bound `ε n ≤ C * exp (-β * m n)`, recursive splitting
     `α (n + 1) ≤ ε (n + 1) + (1 - ε (n + 1)) * α n` with `α 2 < 1`, and trivial parapuzzle fibers,
     proves `volume S = 0` for `S ⊆ {c | InfiniteReturns c}`.
3. **Master `NR_∞ / NR_0` assembly for nonporous `remainingBoundary` and full `InfiniteReturns`:**
   - `infiniteReturns_remainingBoundary_avila_moreira_split_null`: reduces
     `volume {c | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0` to an Avila–Moreira
     `NR_inf ∪ NR_zero` covering of Pass 71's reduced nonporous core `remainingBoundary`.
   - `infiniteReturns_null_of_remainingBoundary_avila_moreira_and_hidden_null`: combines Pass 70's
     exact core split with the `remainingBoundary` Avila–Moreira reduction and `hidden` nullity to
     yield `volume {c | InfiniteReturns c} = 0`.
   - `hidden_body_subset_equipotential`: on every `c ∈ hidden` and `R > 0`,
     `body c ⊆ equipotentialDomain c R`, `0 ∈ equipotentialDomain c R`, and
     `volume (equipotentialDomain c R) ≠ ⊤`.

Honest status: Theorems 3, 4, and 5 are conditional / zero-area criteria; unconditional
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open ReturnRatio ReturnJet Parapuzzle

/-- **Unconditional dynamical Yoccoz-puzzle recurrence for every `InfiniteReturns c` with `Julia.Shrinking c`:** -/
public theorem yoccoz_critical_orbit_returns_to_piece {c : ℂ} {angles : Finset ℂ} {R : ℝ} {n : ℕ}
    (s : InfiniteReturns c) (hsh : Julia.Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (h0 : (0 : ℂ) ∈ yoccozCut c angles R n) :
    (∃ᶠ m : ℕ in atTop, critical m c ∈ yoccozPiece c angles R n 0) ∧
    (0 : ℂ) ∈ returnDomain (quad c) (yoccozPiece c angles R n 0) := by
  have hopen : IsOpen (yoccozPiece c angles R n 0) := isOpen_yoccozPiece hsh hang R n 0
  have hmem : (0 : ℂ) ∈ yoccozPiece c angles R n 0 := mem_puzzlePiece_self h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  have hfreq : ∃ᶠ m : ℕ in atTop, critical m c ∈ yoccozPiece c angles R n 0 :=
    (infiniteReturns_frequently_small_critical s hr).mono fun m hm ↦
      hball (by simpa [mem_ball, dist_zero_right] using hm)
  refine ⟨hfreq, hmem, ?_⟩
  obtain ⟨m, hm⟩ := hfreq.exists
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  rwa [zero_start]

/-- **Dynamical Yoccoz-puzzle containment and finite-measure controls for `InfiniteReturns c`:** -/
public theorem yoccoz_critical_piece_controls {c : ℂ} {angles : Finset ℂ} {R : ℝ} {n : ℕ}
    (s : InfiniteReturns c) (hR : 0 < R) :
    yoccozPiece c angles R n 0 ⊆ equipotentialDomain c (R / 2 ^ n) ∧
    volume (yoccozPiece c angles R n 0) ≠ ⊤ ∧
    Julia.body c ⊆ equipotentialDomain c R :=
  ⟨yoccozPiece_subset_equipotential_pow c angles R n 0,
   volume_yoccozPiece_ne_top c angles R n 0,
   body_subset_equipotentialDomain s.exceptional_mem.1 hR⟩

/-- **Complete Avila–Moreira Lemmas B.4 + B.5 + Theorem B.1 pipeline on concrete parapuzzle pieces over `InfiniteReturns`:** -/
public theorem infiniteReturns_parapuzzle_linear_modulus_uniform_density_null
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {S : Set ℂ}
    {α ε m : ℕ → ℝ} {C β δ B : ℝ}
    (hR_pos : ∀ n, 0 < R n) (hR_anti : Antitone R)
    (hΓ_closed : ∀ n, IsClosed (Γ n)) (hΓ_mono : Monotone Γ)
    (hS : S ⊆ {c : ℂ | InfiniteReturns c})
    (hS_disj : ∀ n, Disjoint S (Γ n))
    (hS_triv : ∀ c ∈ S, (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) = {c})
    (hC : 0 ≤ C) (hβ : 0 < β) (hδ : 0 < δ)
    (hα2 : α 2 < 1)
    (hε0 : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n < 1)
    (hbound : ∀ n, ε n ≤ C * Real.exp (-β * m n))
    (hlin : ∀ n : ℕ, δ * (n : ℝ) - B ≤ m n)
    (hrec : ∀ n, 2 ≤ n → α (n + 1) ≤ ε (n + 1) + (1 - ε (n + 1)) * α n)
    (hdens : ∀ j ≥ 2, ∀ c ∈ S,
      volume (S ∩ parapuzzlePiece R Γ j c) ≤
        ENNReal.ofReal (α j) * volume (parapuzzlePiece R Γ j c)) :
    volume S = 0 := by
  obtain ⟨a, ha, hle⟩ := uniform_bound_lt_one_of_linear_modulus hC hβ hδ hα2 hε0 hε1 hbound hlin hrec
  refine infiniteReturns_parapuzzle_uniform_density_null
    hR_pos hR_anti hΓ_closed hΓ_mono hS hS_disj hS_triv ha (k := 2) fun j hj c hc ↦ ?_
  have hj2 : 2 ≤ j := le_of_lt hj
  exact (hdens j hj2 c hc).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hle j hj2)) zero_le)

/-- **Avila–Moreira `NR_∞ / NR_0` split criterion for `remainingBoundary ∩ InfiniteReturns`:** -/
public theorem infiniteReturns_remainingBoundary_avila_moreira_split_null
    {NR_inf NR_zero : Set ℂ}
    (hsplit : {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional ∧
      ¬PorousIn exceptional c} ⊆ NR_inf ∪ NR_zero)
    (hinf : ∃ (Λ : ℕ → Set ℂ) (E : ℕ → ℕ → Set ℂ) (C r : ℕ → ℝ),
      NR_inf ⊆ ⋃ m : ℕ, limsup (E m) atTop ∧
      ∀ m : ℕ, volume (Λ m) ≠ ⊤ ∧ 0 ≤ C m ∧ 0 ≤ r m ∧ r m < 1 ∧
        ∀ k : ℕ, ∃ Z : ℂ → Set ℂ,
          (∀ x ∈ E m k, x ∈ Z x ∧ Z x ⊆ Λ m ∧ IsOpen (Z x)) ∧
          (∀ x ∈ E m k, ∀ y ∈ E m k, Z x = Z y ∨ Disjoint (Z x) (Z y)) ∧
          (∀ x ∈ E m k, volume (E m k ∩ Z x) ≤ ENNReal.ofReal (C m * (r m) ^ k) * volume (Z x)))
    (hzero : ∃ (Λ X : ℕ → Set ℂ) (α : ℕ → ℝ) (k : ℕ → ℕ),
      NR_zero ⊆ ⋃ m : ℕ, X m ∧
      ∀ m : ℕ, volume (Λ m) ≠ ⊤ ∧ α m < 1 ∧
        ∃ P : ParapuzzleChain (Λ m) (X m),
          ∀ j > k m, ∀ c ∈ X m,
            volume (X m ∩ P.piece j c) ≤ ENNReal.ofReal (α m) * volume (P.piece j c)) :
    volume {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary} = 0 := by
  rw [infiniteReturns_remainingBoundary_nonporous_reduction]
  exact avila_moreira_NR_null_split hsplit hinf hzero

/-- **Master assembly: Avila–Moreira `NR_∞ / NR_0` split on nonporous `remainingBoundary` + `hidden` nullity implies `volume {c | InfiniteReturns c} = 0`:** -/
public theorem infiniteReturns_null_of_remainingBoundary_avila_moreira_and_hidden_null
    {NR_inf NR_zero : Set ℂ}
    (hsplit : {c : ℂ | InfiniteReturns c ∧ c ∈ remainingBoundary ∧ c ∈ coreExceptional ∧
      ¬PorousIn exceptional c} ⊆ NR_inf ∪ NR_zero)
    (hinf : ∃ (Λ : ℕ → Set ℂ) (E : ℕ → ℕ → Set ℂ) (C r : ℕ → ℝ),
      NR_inf ⊆ ⋃ m : ℕ, limsup (E m) atTop ∧
      ∀ m : ℕ, volume (Λ m) ≠ ⊤ ∧ 0 ≤ C m ∧ 0 ≤ r m ∧ r m < 1 ∧
        ∀ k : ℕ, ∃ Z : ℂ → Set ℂ,
          (∀ x ∈ E m k, x ∈ Z x ∧ Z x ⊆ Λ m ∧ IsOpen (Z x)) ∧
          (∀ x ∈ E m k, ∀ y ∈ E m k, Z x = Z y ∨ Disjoint (Z x) (Z y)) ∧
          (∀ x ∈ E m k, volume (E m k ∩ Z x) ≤ ENNReal.ofReal (C m * (r m) ^ k) * volume (Z x)))
    (hzero : ∃ (Λ X : ℕ → Set ℂ) (α : ℕ → ℝ) (k : ℕ → ℕ),
      NR_zero ⊆ ⋃ m : ℕ, X m ∧
      ∀ m : ℕ, volume (Λ m) ≠ ⊤ ∧ α m < 1 ∧
        ∃ P : ParapuzzleChain (Λ m) (X m),
          ∀ j > k m, ∀ c ∈ X m,
            volume (X m ∩ P.piece j c) ≤ ENNReal.ofReal (α m) * volume (P.piece j c))
    (hhid : volume {c : ℂ | InfiniteReturns c ∧ c ∈ hidden ∧ c ∈ coreExceptional} = 0) :
    volume {c : ℂ | InfiniteReturns c} = 0 := by
  rw [infiniteReturns_null_iff_core_boundary_and_core_hidden_null]
  refine ⟨?_, hhid⟩
  have hrb0 := infiniteReturns_remainingBoundary_avila_moreira_split_null hsplit hinf hzero
  refine measure_mono_null ?_ hrb0
  rintro c ⟨s, hr, _⟩
  exact ⟨s, hr⟩

/-- **Unconditional dynamical equipotential containment on `hidden`:** -/
public theorem hidden_body_subset_equipotential {c : ℂ} {R : ℝ}
    (hh : c ∈ hidden) (hR : 0 < R) :
    Julia.body c ⊆ equipotentialDomain c R ∧
    (0 : ℂ) ∈ equipotentialDomain c R ∧
    volume (equipotentialDomain c R) ≠ ⊤ := by
  have hcM : c ∈ M := interior_subset hh.1
  have hsub := body_subset_equipotentialDomain hcM hR
  have h0 : (0 : ℂ) ∈ Julia.body c := Julia.origin hcM
  exact ⟨hsub, hsub h0, volume_equipotentialDomain_ne_top c R⟩

end
end MandelbrotArea.Periods
