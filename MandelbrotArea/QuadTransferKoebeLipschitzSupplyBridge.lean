module

public import MandelbrotArea.QuadTransferKoebeHiddenLandingDiskBridge
public import MandelbrotArea.RimReturnGapSupply
public import MandelbrotArea.RimReturnGapFactorUniform

/-!
# Pass 83: Koebe Lipschitz/Bi-Lipschitz Bounds on Hidden Inverse Disks & Unconditional `¬Missing` / `Supply` / `Synchronized` Bridges

Records an important structural verification from `RimReturnGapSupply.not_missing`:
`Missing c` is **unconditionally false** on every `Renorm.InfiniteReturns c`
parameter (so `Missing`-conditioned corollaries are vacuous on `InfiniteReturns`,
whereas the general `Hidden` Koebe theorems of Passes 81–82 remain non-vacuous).

1. `hidden_koebe_lipschitz_and_modulus_growth`: from Pass 82's universal `(27 / 4) * A`
   derivative ceiling on the convex Koebe half-disk `ball z (R / (8 * A))`, proves the
   explicit Lipschitz bound `‖(quad c)^[m] x - (quad c)^[m] y‖ ≤ ((27 / 4) * A) * ‖x - y‖`
   and modulus growth `‖(quad c)^[m] x‖ ≤ ((27 / 4) * A) * ‖x - z‖` from `(quad c)^[m] z = 0`.
2. `hidden_koebe_inverse_lower_expansion`: explicit lower bi-Lipschitz expansion
   `(4 / (27 * A)) * ‖w₁ - w₂‖ ≤ ‖G w₁ - G w₂‖` whenever `G w₁, G w₂ ∈ ball z (R / (8 * A))`.
3. `infiniteReturns_not_missing_and_uniform_supply`: unconditionally proves `¬ Missing c`
   for every `InfiniteReturns c`, universal `Supply c A`, and `Synchronized c A`
   on every `InfiniteReturns c` in `coreExceptional`.
4. `infiniteReturns_guided_slow_precritical`: unconditional bridge from
   `RimReturnGapFactorUniform.guided` producing comparable-scale `Slow c z q A B`
   precritical points at every `Guided c n k L η`.
5. `coreExceptional_guided_eventually_no_contact`: on `coreExceptional`, every
   `Factor.guided` precritical landing at sufficiently large depth `q` obeys `¬ Contact c z q`.
6. `infiniteReturns_synchronized_or_ample_and_nonsync_null`: universal `A > 0` such that
   every `InfiniteReturns c` satisfies `Ample c ∨ Synchronized c A`, and
   `volume {c | InfiniteReturns c ∧ ¬ Synchronized c A} = 0`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferKoebeLipschitzSupplyBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension
open MandelbrotArea.Periods.QuadTransferPrecriticalLandingsHiddenBridge
open MandelbrotArea.Periods.QuadTransferKoebeHiddenLandingDiskBridge

private lemma quad_iter_diff (c : ℂ) (m : ℕ) : Differentiable ℂ ((quad c)^[m]) :=
  (show Differentiable ℂ (quad c) from fun w ↦ (quad_deriv c w).differentiableAt).iterate m

/-- **Explicit Lipschitz & modulus-growth bounds on the Koebe half-disk `ball z (R / (8 * A))`:**
For any `Hidden c m z R` (`R > 0`) with `‖deriv ((quad c)^[m]) z‖ ≤ A` (`A > 0`),
`(quad c)^[m]` is `((27 / 4) * A)`-Lipschitz on `ball z (R / (8 * A))`, and when
`(quad c)^[m] z = 0` satisfies `‖(quad c)^[m] x‖ ≤ ((27 / 4) * A) * ‖x - z‖`. -/
public theorem hidden_koebe_lipschitz_and_modulus_growth {c z : ℂ} {m : ℕ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hhid : Hidden c m z R) :
    (∀ x ∈ ball z (R / (8 * A)), ∀ y ∈ ball z (R / (8 * A)),
      ‖(quad c)^[m] x - (quad c)^[m] y‖ ≤ ((27 / 4) * A) * ‖x - y‖) ∧
    ((quad c)^[m] z = 0 → ∀ x ∈ ball z (R / (8 * A)),
      ‖(quad c)^[m] x‖ ≤ ((27 / 4) * A) * ‖x - z‖) := by
  obtain ⟨_, _, _, hbd⟩ := hidden_koebe_half_disk_forward_deriv_upper hR hA hderiv hhid
  have hlip : ∀ x ∈ ball z (R / (8 * A)), ∀ y ∈ ball z (R / (8 * A)),
      ‖(quad c)^[m] x - (quad c)^[m] y‖ ≤ ((27 / 4) * A) * ‖x - y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ quad_iter_diff c m u)
      hbd (convex_ball z (R / (8 * A))) hy hx
  refine ⟨hlip, fun hz0 x hx ↦ ?_⟩
  have hzmem : z ∈ ball z (R / (8 * A)) := mem_ball_self (by positivity)
  simpa only [hz0, sub_zero] using hlip x hx z hzmem

/-- **Lower bi-Lipschitz expansion of a `Hidden` inverse branch `G` on the Koebe half-disk:**
Whenever `G w₁, G w₂ ∈ ball z (R / (8 * A))` with `w₁, w₂ ∈ ball 0 R`, we have
`(4 / (27 * A)) * ‖w₁ - w₂‖ ≤ ‖G w₁ - G w₂‖`. -/
public theorem hidden_koebe_inverse_lower_expansion {c z : ℂ} {m : ℕ} {R A : ℝ} {G : ℂ → ℂ}
    (hR : 0 < R) (hA : 0 < A) (hderiv : ‖deriv ((quad c)^[m]) z‖ ≤ A)
    (hGa : AnalyticOnNhd ℂ G (ball 0 R)) (hG0 : G 0 = z)
    (hGspec : ∀ w ∈ ball (0 : ℂ) R, (quad c)^[m] (G w) = w ∧ G w ≠ c)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) R) (hw₂ : w₂ ∈ ball (0 : ℂ) R)
    (hGw₁ : G w₁ ∈ ball z (R / (8 * A))) (hGw₂ : G w₂ ∈ ball z (R / (8 * A))) :
    (4 / (27 * A)) * ‖w₁ - w₂‖ ≤ ‖G w₁ - G w₂‖ := by
  have hhid : Hidden c m z R := ⟨G, hGa, hG0, hGspec⟩
  have hlip := (hidden_koebe_lipschitz_and_modulus_growth hR hA hderiv hhid).1 (G w₁) hGw₁ (G w₂) hGw₂
  rw [(hGspec w₁ hw₁).1, (hGspec w₂ hw₂).1] at hlip
  have hpos : 0 < (27 / 4 : ℝ) * A := by positivity
  have h1 : ‖w₁ - w₂‖ / ((27 / 4) * A) ≤ ‖G w₁ - G w₂‖ :=
    (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hlip)
  have heq : (4 / (27 * A)) * ‖w₁ - w₂‖ = ‖w₁ - w₂‖ / ((27 / 4) * A) := by
    field_simp [hA.ne']
  linarith

/-- **Unconditional refutation of `Missing` and universal `Supply` / `Synchronized`:**
Every `Renorm.InfiniteReturns c` parameter satisfies `¬ Missing c`; moreover,
a single universal `A > 0` yields `Supply c A` on all of `InfiniteReturns` and
`Synchronized c A` on every `InfiniteReturns c` parameter in `coreExceptional`. -/
public theorem infiniteReturns_not_missing_and_uniform_supply :
    (∀ c : ℂ, Renorm.InfiniteReturns c → ¬ Missing c) ∧
    ∃ A : ℝ, 0 < A ∧
      (∀ c : ℂ, Renorm.InfiniteReturns c → Supply c A) ∧
      (∀ c : ℂ, Renorm.InfiniteReturns c → c ∈ coreExceptional → Synchronized c A) := by
  obtain ⟨A, hA, hsup⟩ := Factor.twelve
  refine ⟨fun c hc ↦ Gap.not_missing hc, A, hA, hsup, fun c hc hcore ↦ ?_⟩
  exact (hsup c hc).synchronized hc hcore.2.2.2.2.2.2 hA

/-- **Unconditional `Factor.guided` precritical landings at arbitrary comparison factor `B > 1`:** -/
public theorem infiniteReturns_guided_slow_precritical {η B : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hB : 1 < B) :
    ∃ A T : ℝ, 0 < A ∧ 1 ≤ T ∧ ∀ {c : ℂ} {n k : ℕ} {L : ℝ},
      Renorm.InfiniteReturns c → Guided c n k L η →
      ∃ q z, 0 < q ∧ q ≤ k + 1 ∧ L ≤ 2 * ‖z‖ ∧ ‖z‖ ≤ T * L ∧ Ramified.Slow c z q A B :=
  Factor.guided hη0 hη1 hB

/-- **Eventual `¬Contact` for all `Factor.guided` precritical landings on `coreExceptional`:**
For every `0 < η < 1` and `1 < B`, the universal `A > 0` from `Factor.guided` ensures that
on every `c ∈ coreExceptional`, all sufficiently deep `Slow c z q A B` landings satisfy
`¬ Ramified.Contact c z q`. -/
public theorem coreExceptional_guided_eventually_no_contact {η B : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hB : 1 < B) :
    ∃ A T : ℝ, 0 < A ∧ 1 ≤ T ∧ ∀ {c : ℂ}, c ∈ coreExceptional →
      (∀ {n k : ℕ} {L : ℝ}, Renorm.InfiniteReturns c → Guided c n k L η →
        ∃ q z, 0 < q ∧ q ≤ k + 1 ∧ L ≤ 2 * ‖z‖ ∧ ‖z‖ ≤ T * L ∧ Ramified.Slow c z q A B) ∧
      (∀ᶠ q : ℕ in atTop, ∀ z : ℂ, Ramified.Slow c z q A B → ¬ Ramified.Contact c z q) := by
  obtain ⟨A, T, hA, hT, hguid⟩ := Factor.guided hη0 hη1 hB
  refine ⟨A, T, hA, hT, fun hc ↦ ⟨fun hinf hg ↦ hguid hinf hg, ?_⟩⟩
  filter_upwards [coreExceptional_eventually_no_slow_contact hc hA (le_of_lt hB)] with q hq z hslow hcon
  exact hq z ⟨hslow, hcon⟩

/-- **Universal `Ample ∨ Synchronized` dichotomy and non-synchronized nullity on `InfiniteReturns`:**
There exists a universal `A > 0` such that every `InfiniteReturns c` satisfies
`Ample c ∨ Synchronized c A`, and consequently `volume {c | InfiniteReturns c ∧ ¬ Synchronized c A} = 0`. -/
public theorem infiniteReturns_synchronized_or_ample_and_nonsync_null :
    ∃ A : ℝ, 0 < A ∧
      (∀ c : ℂ, Renorm.InfiniteReturns c → Ample c ∨ Synchronized c A) ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ Synchronized c A} = 0 := by
  obtain ⟨A, hA, hsync⟩ := Factor.synchronized
  refine ⟨A, hA, fun c hc ↦ ?_, ?_⟩
  · by_cases ha : Ample c
    · exact Or.inl ha
    · exact Or.inr (hsync c hc ha)
  · refine measure_mono_null ?_ infiniteReturns_ample_null
    rintro c ⟨hc, hns⟩
    refine ⟨hc, ?_⟩
    by_contra hna
    exact hns (hsync c hc hna)

end
end MandelbrotArea.Periods.QuadTransferKoebeLipschitzSupplyBridge
