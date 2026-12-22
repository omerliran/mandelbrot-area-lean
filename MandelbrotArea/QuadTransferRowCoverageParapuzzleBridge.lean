module

public import MandelbrotArea.QuadTransferBoundaryInradiusLaminarBridge
public import MandelbrotArea.Parapuzzle

/-!
# Pass 73: Period-Uniform `RowCoverage` Inradius Obstructions, `InfiniteReturns` Parapuzzle Density Nullity, and Non-Triviality of Parapuzzle Fibers on `hidden`

This module combines Pass 72 (`QuadTransferBoundaryInradiusLaminarBridge`), `RowCoverage`
(`CenterCount`), and `Parapuzzle` using only prebuilt `.olean` imports:

1. **Period-uniform hyperbolic-center inradius obstructions & zero-area carving (unconditional):**
   - `not_ample_eventually_inradius_lt_mul_dist`: on every `¬Ample c` and every `r > 0`,
     eventually for all periods `n` and all centers `b` of period `n`, `inradius b < r * dist c b.val`
     (combining `CenterCount.obstruction` and `CenterCount.rich_center`).
   - `not_ample_eventually_frontier_near_center`: on every `¬Ample c` and every `r > 0`,
     eventually every period-`n` center `b` has `(ball b.val (r * dist c b.val) ∩ frontier M).Nonempty`.
   - `infiniteReturns_period_inradius_ratio_null`: unconditional `volume = 0` for `InfiniteReturns`
     parameters with `r * dist c b.val ≤ inradius b` for infinitely many periods `n` (no `inradius b ≤ δ`
     assumption required).
2. **Concrete `Parapuzzle` wiring for `InfiniteReturns` & exact fiber dichotomy on `hidden`:**
   - `infiniteReturns_subset_paramEquipotential`: for every `R > 0`, `{c | InfiniteReturns c} ⊆ paramEquipotential R`.
   - `infiniteReturns_parapuzzle_uniform_density_null`: any subset `S ⊆ {c | InfiniteReturns c}`
     disjoint from monotone closed cuts `Γ n` with trivial parapuzzle fibers and uniform density
     `≤ α < 1` on `parapuzzlePiece R Γ j c` beyond depth `k` has `volume S = 0`.
   - `hidden_parapuzzle_fiber_nontrivial`: for every `c ∈ hidden`, every positive height sequence
     `R : ℕ → ℝ`, and every cut sequence `Γ : ℕ → Set ℂ` disjoint from `interior M` (in particular
     every parameter external-ray graph), there exists `ρ > 0` with
     `ball c ρ ⊆ ⋂ n, parapuzzlePiece R Γ n c`, so `(⋂ n, closure (parapuzzlePiece R Γ n c)) ≠ {c}`.
     (Rigorously proving that parameter-ray parapuzzle shrinking acts exclusively on `remainingBoundary`,
     never on `hidden`.)

Honest status: Theorems 3 and 5 are unconditional zero-area criteria/sub-locus theorems;
unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open ReturnRatio ReturnJet Parapuzzle

/-- **Period-uniform hyperbolic-center inradius obstruction on `¬Ample c`:** -/
public theorem not_ample_eventually_inradius_lt_mul_dist {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hna : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ↑centers, index b = n → inradius b < r * dist c b.val := by
  filter_upwards [CenterCount.obstruction hr hna] with n hn b hb
  exact (CenterCount.rich_center b).mp (hn b hb)

/-- **Period-uniform frontier proximity near every high-period center on `¬Ample c`:** -/
public theorem not_ample_eventually_frontier_near_center {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hna : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ↑centers, index b = n →
      (ball b.val (r * dist c b.val) ∩ frontier M).Nonempty := by
  filter_upwards [CenterCount.obstruction hr hna] with n hn b hb
  exact CenterCount.rich_iff.mp (hn b hb)

/-- **Unconditional zero-area theorem for `InfiniteReturns` parameters with bounded center-distance/inradius ratio at infinitely many periods `n`:** -/
public theorem infiniteReturns_period_inradius_ratio_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ᶠ n : ℕ in atTop, ∃ b : ↑centers, index b = n ∧ r * dist c b.val ≤ inradius b} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) ample_null
  obtain ⟨s, r, hr, hfreq⟩ := h
  refine ⟨s.exceptional_mem.1, CenterCount.coverage hr (hfreq.mono ?_)⟩
  rintro n ⟨b, hb, hle⟩
  exact ⟨b, hb, fun hrich ↦ hle.not_gt ((CenterCount.rich_center b).mp hrich)⟩

/-- **Every `InfiniteReturns` parameter lies inside every positive-height parameter equipotential domain:** -/
public theorem infiniteReturns_subset_paramEquipotential {R : ℝ} (hR : 0 < R) :
    {c : ℂ | InfiniteReturns c} ⊆ paramEquipotential R := by
  intro c s
  show Real.exp (-R) < paramPotential c
  rw [paramPotential_eq_one_of_mem_M s.exceptional_mem.1]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- **Concrete parapuzzle uniform-density zero-area criterion for any `S ⊆ {c | InfiniteReturns c}`:** -/
public theorem infiniteReturns_parapuzzle_uniform_density_null
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {S : Set ℂ}
    (hR_pos : ∀ n, 0 < R n) (hR_anti : Antitone R)
    (hΓ_closed : ∀ n, IsClosed (Γ n)) (hΓ_mono : Monotone Γ)
    (hS : S ⊆ {c : ℂ | InfiniteReturns c})
    (hS_disj : ∀ n, Disjoint S (Γ n))
    (hS_triv : ∀ c ∈ S, (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) = {c})
    {α : ℝ} (hα : α < 1) {k : ℕ}
    (hdens : ∀ j > k, ∀ c ∈ S,
      volume (S ∩ parapuzzlePiece R Γ j c) ≤
        ENNReal.ofReal α * volume (parapuzzlePiece R Γ j c)) :
    volume S = 0 := by
  refine volume_eq_zero_of_uniform_parapuzzle_density hR_anti hΓ_closed hΓ_mono ?_ hS_triv hα hdens
  intro n c hc
  exact ⟨infiniteReturns_subset_paramEquipotential (hR_pos n) (hS hc),
    Set.disjoint_left.mp (hS_disj n) hc⟩

/-- **Every `c ∈ hidden` has non-trivial parapuzzle fibers for any cut sequence disjoint from `interior M` (in particular any parameter external-ray graph):** -/
public theorem hidden_parapuzzle_fiber_nontrivial {c : ℂ} {R : ℕ → ℝ} {Γ : ℕ → Set ℂ}
    (hh : c ∈ hidden) (hR_pos : ∀ n, 0 < R n)
    (hΓ_disj : ∀ n, Disjoint (Γ n) (interior M)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ball c ρ ⊆ ⋂ n : ℕ, parapuzzlePiece R Γ n c ∧
      (⋂ n : ℕ, closure (parapuzzlePiece R Γ n c)) ≠ {c} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hh.1
  have hsub : ∀ n : ℕ, ball c ρ ⊆ parapuzzlePiece R Γ n c := by
    intro n
    have hdom : ball c ρ ⊆ paramCutDomain R Γ n := by
      intro z hz
      have hzInt : z ∈ interior M := hball hz
      refine ⟨?_, fun hzΓ ↦ Set.disjoint_left.mp (hΓ_disj n) hzΓ hzInt⟩
      show Real.exp (-R n) < paramPotential z
      rw [paramPotential_eq_one_of_mem_M (interior_subset hzInt)]
      exact Real.exp_lt_one_iff.mpr (by linarith [hR_pos n])
    exact (convex_ball c ρ).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hρ) hdom
  refine ⟨ρ, hρ, subset_iInter hsub, ?_⟩
  intro heq
  have hw_ball : c + ((ρ / 2 : ℝ) : ℂ) ∈ ball c ρ := by
    rw [mem_ball, dist_eq_norm]
    simp [abs_of_pos hρ]
    linarith
  have hw_inter : c + ((ρ / 2 : ℝ) : ℂ) ∈ ⋂ n : ℕ, closure (parapuzzlePiece R Γ n c) :=
    mem_iInter.mpr fun n ↦ subset_closure (hsub n hw_ball)
  rw [heq, mem_singleton_iff] at hw_inter
  have hzero : ((ρ / 2 : ℝ) : ℂ) = 0 := by linear_combination hw_inter
  have hzeroR : ρ / 2 = 0 := Complex.ofReal_eq_zero.mp hzero
  linarith

end
end MandelbrotArea.Periods
