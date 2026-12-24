module

public import MandelbrotArea.QuadTransferPorosityReciprocalBridge
public import MandelbrotArea.BoundaryHits
public import MandelbrotArea.AreaDensity

/-!
# Pass 72: Hyperbolic-Center Inradius Porosity, Boundary-Visits Nullity, Nonporous Center-Ratio Divergence, and Avila–Moreira Laminar-Density Elimination on `InfiniteReturns`

This module combines Pass 71 (`QuadTransferPorosityReciprocalBridge`), `BoundaryHits`
(`BoundaryCoverage`), and `AreaDensity` (`Parapuzzle`) using only prebuilt `.olean` imports:

1. **Hyperbolic-center inradius porosity & zero-area carving (unconditional):**
   - `center_closedBall_half_inradius_subset_attracting`: for every hyperbolic center `b : ↑centers`,
     `closedBall b.val (inradius b / 2) ⊆ attracting`.
   - `infiniteReturns_center_inradius_approx_porous`: any parameter approximated by hyperbolic
     centers at bounded distance-to-inradius ratio (`dist c b.val ≤ C * inradius b` for arbitrarily
     small `inradius b`) is porous in `exceptional` (`PorousIn exceptional c`).
   - `infiniteReturns_center_inradius_approx_null`: unconditional `volume = 0` for all
     `InfiniteReturns` parameters approximated by hyperbolic centers at bounded distance/inradius ratio.
   - `nonporous_remainingBoundary_center_ratio_diverges`: on every nonporous parameter (in
     particular every point of Pass 71's reduced nonporous `remainingBoundary` locus and every
     `c ∈ hidden`), `dist c b.val / inradius b → ∞` as `inradius b → 0`.
2. **`BoundaryCoverage.visits` zero-area theorem (unconditional):**
   - `infiniteReturns_boundary_visits_null`: unconditional `volume = 0` for all `InfiniteReturns`
     boundary parameters lying in `BoundaryCoverage.visits (fun _ ↦ d) n` for infinitely many `n`
     (via `BoundaryCoverage.score_near` + `ample_of_scores`).
3. **Avila–Moreira laminar-density zero-area criterion for `InfiniteReturns` subsets:**
   - `infiniteReturns_laminar_density_null`: any subset `S ⊆ {c : ℂ | InfiniteReturns c}`
     (including either `remainingBoundary ∩ coreExceptional ∧ ¬PorousIn exceptional` or
     `hidden ∩ coreExceptional`) admitting open laminar parameter partitions with uniform
     density `≤ α < 1` has `volume S = 0`.

Honest status: Theorems 3, 5, and 6 are unconditional zero-area criteria/sub-locus theorems;
unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open ReturnRatio ReturnJet

/-- **Every hyperbolic center `b` carries a closed attracting disk of radius `inradius b / 2`:** -/
public theorem center_closedBall_half_inradius_subset_attracting (b : ↑centers) :
    closedBall b.val (inradius b / 2) ⊆ attracting := by
  intro z hz
  have hpos : 0 < inradius b := inradius_pos b
  have hball : z ∈ ball b.val (inradius b) := by
    rw [mem_ball]
    have hle : dist z b.val ≤ inradius b / 2 := mem_closedBall.mp hz
    linarith
  rw [exact_disk b] at hball
  have hcomp : z ∈ (componentOf b).val := ball_infDist_compl_subset hball
  exact connectedComponentIn_subset attracting b.val hcomp

/-- **Bounded-ratio hyperbolic-center inradius approximation forces `PorousIn exceptional c`:** -/
public theorem infiniteReturns_center_inradius_approx_porous {c : ℂ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ b : ↑centers, inradius b ≤ δ ∧ dist c b.val ≤ C * inradius b) :
    PorousIn exceptional c := by
  obtain ⟨C, hC, happrox⟩ := h
  refine ⟨2 * C, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨b, hinrad, hdist⟩ := happrox (2 * δ) (by positivity)
  have hpos : 0 < inradius b := inradius_pos b
  refine ⟨b.val, inradius b / 2, half_pos hpos, by linarith, by linarith, ?_⟩
  exact Set.disjoint_left.mpr fun z hz hze ↦
    hze.2 (center_closedBall_half_inradius_subset_attracting b hz)

/-- **Unconditional zero-area theorem for `InfiniteReturns` parameters approximated by hyperbolic centers at bounded distance/inradius ratio:** -/
public theorem infiniteReturns_center_inradius_approx_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
        ∃ b : ↑centers, inradius b ≤ δ ∧ dist c b.val ≤ C * inradius b} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_porous_null
  exact ⟨hc.1, infiniteReturns_center_inradius_approx_porous hc.2⟩

/-- **Pointwise geometric obstruction on all nonporous parameters (including reduced `remainingBoundary` and `hidden`): `dist c b / inradius b → ∞` as `inradius b → 0`:** -/
public theorem nonporous_remainingBoundary_center_ratio_diverges {c : ℂ}
    (hnp : ¬PorousIn exceptional c) (C : ℝ) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ↑centers, inradius b ≤ δ → C * inradius b < dist c b.val := by
  by_contra h
  push Not at h
  exact hnp (infiniteReturns_center_inradius_approx_porous ⟨C, hC, h⟩)

/-- **Unconditional zero-area theorem for `InfiniteReturns` boundary parameters lying in `BoundaryCoverage.visits (fun _ ↦ d) n` for infinitely many `n`:** -/
public theorem infiniteReturns_boundary_visits_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ (hc : c ∈ frontier M) (d : ℝ), 0 < d ∧
        ∃ᶠ n : ℕ in atTop,
          (⟨c, hc⟩ : BoundaryCoverage.Edge) ∈ BoundaryCoverage.visits (fun _ ↦ d) n} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) ample_null
  obtain ⟨s, hc, d, hd, hfreq⟩ := h
  refine ⟨s.exceptional_mem.1, ?_⟩
  obtain ⟨q, hq_mono, hq_vis⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp hfreq)
  have hcomp : ∀ k : ℕ, ∃ U : ↑components, period U = q k + 1 ∧ score c U ≤ (1 + d) ^ 2 := by
    intro k
    obtain ⟨b, hidx, hclose⟩ := hq_vis k
    refine ⟨componentOf b, ?_, (BoundaryCoverage.score_near hd hclose).le⟩
    have hp : index b + 1 = period (componentOf b) := Nat.sub_add_cancel (period_pos (componentOf b))
    omega
  choose U hper hscore using hcomp
  have hinj : Injective U := fun i j hij ↦
    hq_mono.injective (Nat.succ.inj ((hper i).symm.trans ((congrArg period hij).trans (hper j))))
  exact ample_of_scores U hinj (K := (1 + d) ^ 2) (by positivity)
    fun k ↦ (hscore k).trans (le_mul_of_one_le_right (by positivity) (by simp))

/-- **Avila–Moreira laminar-density zero-area criterion for any subset `S ⊆ {c : ℂ | InfiniteReturns c}`:** -/
public theorem infiniteReturns_laminar_density_null {S : Set ℂ} {α : ℝ}
    (hS : S ⊆ {c : ℂ | InfiniteReturns c}) (hα : α < 1)
    (hpart : ∀ Y : Set ℂ, IsOpen Y → S ⊆ Y →
      ∃ Z : ℂ → Set ℂ,
        (∀ x ∈ S, x ∈ Z x ∧ Z x ⊆ Y ∧ IsOpen (Z x)) ∧
        (∀ x ∈ S, ∀ y ∈ S, Z x = Z y ∨ Disjoint (Z x) (Z y)) ∧
        (∀ x ∈ S, volume (S ∩ Z x) ≤ ENNReal.ofReal α * volume (Z x))) :
    volume S = 0 := by
  have hSsubM : S ⊆ M := fun c hc ↦ (hS hc).exceptional_mem.1
  have hSfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSsubM Interior.finite_M
  exact Parapuzzle.null_of_laminar_density_lt_one hSfin hα hpart

end
end MandelbrotArea.Periods
