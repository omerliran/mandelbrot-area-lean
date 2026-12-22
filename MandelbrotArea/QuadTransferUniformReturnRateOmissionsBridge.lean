module

public import MandelbrotArea.QuadTransferTransportCoverageAnchorBridge
public import MandelbrotArea.UniformEscape
public import MandelbrotArea.UniformGap
public import MandelbrotArea.UniformJet
public import MandelbrotArea.UniformOmissions
public import MandelbrotArea.UniformPassage
public import MandelbrotArea.UniformRate
public import MandelbrotArea.UniformReturn
public import MandelbrotArea.UniformShrinking
public import MandelbrotArea.Uniformization

/-!
# Pass 100: Universal Return-Rate & PrefixTest Obstructions, Uniform Omissions, Kneading Gaps, Shadow Jet Curvature, Shrinking, and Hyperbolic Component Uniformization

Bridges the prebuilt `Uniform*` family (`UniformEscape`, `UniformGap`, `UniformJet`,
`UniformOmissions`, `UniformPassage`, `UniformRate`, `UniformReturn`, `UniformShrinking`,
`Uniformization`) with Pass 99's transport obstructions onto `Renorm.InfiniteReturns` and
`coreExceptional`:

1. `coreExceptional_universal_return_prefixTest_obstruction`: combines `UniformReturn.uniform_return`
   with Pass 99's `coreExceptional_transport_obstruction_suite` to obtain a **single universal
   constant `K > 0`** such that every `c ∈ coreExceptional` with `InfiniteReturns c` and every
   `δ > 0` has infinitely many deep returns `i` simultaneously satisfying `‖critical i c‖ < δ`,
   `‖dyn c (i + 1)‖ < K`, no `Chain c i f` passing `PrefixTest`, and no `Isolated c i R`
   passing `PrefixTest`.
2. `infiniteReturns_universal_deep_visits_level_returns_and_rate`: packages
   `UniformReturn.deep_visits` (with `Visit.near` and `Visit.after`),
   `UniformReturn.level_return`, and `UniformRate.uniform_rate` on `InfiniteReturns`.
3. `uniform_omissions_core_and_convex_package`: packages `Punctures.Omits.{sub, inv, across}`
   and `Punctures.Core.{sub, inside, dist_le, apply}`.
4. `uniform_kneading_gap_and_escape_dominance`: packages `Kneading.{family_gap, long_gap, total,
   final_upper}` and `ReturnRatio.escape_dominates`.
5. `uniform_jet_shadow_curvature_and_shrinking`: packages `ReturnJet.Shadow.{nonzero, bound,
   normalized}` and `Julia.{compact_shrinking, SmallPreimages.pull}`.
6. `uniformization_unique_component_center_and_passage`: packages `Periods.{component_center,
   center_unique, Branch.onto}` and `Renorm.Landing.Base.passage`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferUniformReturnRateOmissionsBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.SummableOrbit
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.ReturnJet.Reciprocal
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open MandelbrotArea.Schottky
open MandelbrotArea.Rigidity

/-- **Universal-constant deep-return `PrefixTest` obstruction on `coreExceptional`:**
Combines `UniformReturn.uniform_return` with Pass 99's `coreExceptional_transport_obstruction_suite`
to produce a single universal `K > 0` such that every `c ∈ coreExceptional` with
`InfiniteReturns c` and every `δ > 0` has infinitely many returns `i` with `‖critical i c‖ < δ`,
`‖dyn c (i + 1)‖ < K`, and every `Chain` and `Isolated` chart at `i` failing `PrefixTest`. -/
public theorem coreExceptional_universal_return_prefixTest_obstruction :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
      ∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop,
        ‖critical i c‖ < δ ∧ ‖dyn c (i + 1)‖ < K ∧
        (∀ f R, Chain c i f → ‖dyn c i‖ * ‖deriv f 0‖ = R → ¬ PrefixTest c i R) ∧
        (∀ R, Isolated c i R → ¬ PrefixTest c i R) := by
  obtain ⟨K, hK, hret⟩ := Carve.uniform_return
  refine ⟨K, hK, fun {c} hinf hc δ hδ => ?_⟩
  have hsuite :=
    QuadTransferTransportCoverageAnchorBridge.coreExceptional_transport_obstruction_suite hinf hc
  have hch := hsuite.2.2.2.1 K hK
  have hiso := hsuite.2.2.2.2 K hK
  have hfreq := hret c hinf δ hδ
  exact (hfreq.and_eventually (hch.and hiso)).mono fun i ⟨⟨hcrit, hdyn⟩, hnc, hni⟩ =>
    ⟨hcrit, hdyn, hnc hdyn.le, hni hdyn.le⟩

/-- **Universal deep visits, level returns, and separation rate on `InfiniteReturns`:** -/
public theorem infiniteReturns_universal_deep_visits_level_returns_and_rate :
    (∃ τ C : ℝ, 0 < τ ∧ Carve.Budget C ∧ ∀ c, Renorm.InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ i f g v, Carve.Visit c R τ i f g v ∧
        ‖critical i c‖ < 1024 * R ∧ τ * R * ‖dyn c i‖ < Carve.limit C ∧
        ‖dyn c (i + 1)‖ < 2048 * Carve.limit C / τ) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ {c n U V}, Renorm.InfiniteReturns c → Level c (n + 1) U V →
      ∃ R, 0 < R ∧ IsGreatest (norm '' filled ((quad c)^[n + 1]) U) R ∧
        ∃ i ≤ n, ‖critical i c‖ < 2048 * R ∧ R * ‖dyn c i‖ < K ∧ ‖dyn c (i + 1)‖ < K) ∧
    (∃ L : ℕ, ∀ c ∈ M, Separation.Rate c L) := by
  refine ⟨?_, Carve.level_return, ?_⟩
  · obtain ⟨τ, C, hτ, hB, hdv⟩ := Carve.deep_visits
    refine ⟨τ, C, hτ, hB, fun c hinf δ hδ => ?_⟩
    obtain ⟨R, hR0, hRδ, i, f, g, v, hv, hlim⟩ := hdv c hinf δ hδ
    exact ⟨R, hR0, hRδ, i, f, g, v, hv, hv.near, hlim, hv.after hτ hlim⟩
  · exact Separation.uniform_rate

/-- **Uniform Montel/omission distortion across convex domains and `Core` disks:** -/
public theorem uniform_omissions_core_and_convex_package
    {f : ℂ → ℂ} {b : ℂ} {R r D L B : ℝ}
    (hcore : Punctures.Core b R r D L) (hom : Punctures.Omits f b R) (hB : 1 ≤ B) :
    (∀ {a x : ℂ}, a ∈ closedBall b r → x ∈ closedBall b r →
      ball a D ⊆ ball b R ∧ dist a x ≤ D * L ∧ (‖f a‖ ≤ B → ‖f x‖ ≤ Punctures.cost L B)) ∧
    Punctures.Omits (fun z => (f z)⁻¹) b R :=
  ⟨fun ha hx => ⟨hcore.sub ha, hcore.dist_le ha hx, fun hfa => hcore.apply ha hx hom hB hfa⟩,
   hom.inv⟩

/-- **Uniform kneading-row gap forcing and exponential escape dominance outside `M`:** -/
public theorem uniform_kneading_gap_and_escape_dominance :
    (∀ {A : ℕ → ℝ} {δ : ℝ}, Summable A → (∀ i, 0 ≤ A i) → 0 < δ →
      ∃ N, ∀ x n, N ≤ n → Row x n → Dominated A x n →
        Kneading.Away x n δ → Gap x n) ∧
    (∀ {q : ℕ}, 0 < q →
      ∃ N, ∀ x m, N ≤ m → Row x q → Row x (q * (m + 2)) →
        Kneading.Run x q m → Gap x (q * (m + 2))) ∧
    (∀ {z : ℂ}, z ∉ M → ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 2 * n < N →
      ‖critical n z‖ * Real.exp (33 + 12 * (n : ℝ)) < ‖critical N z‖) :=
  ⟨fun hs hp hδ => Kneading.family_gap hs hp hδ,
   fun hq => Kneading.long_gap hq,
   fun hz => ReturnRatio.escape_dominates hz⟩

/-- **Uniform shadow jet curvature and compact shrinking preimages:** -/
public theorem uniform_jet_shadow_curvature_and_shrinking :
    (∀ {n : ℕ} {a : ℂ} {g : ℂ → ℂ}, ReturnJet.Shadow n a g →
      (∀ j < n, critical j a ≠ 0) →
      deriv (ReturnJet.K n g) a ≠ 0 ∧
      ‖deriv (deriv (ReturnJet.K n g)) a / (deriv (ReturnJet.K n g) a) ^ 2 + 2‖ ≤ 20 ∧
      ‖deriv (deriv (ReturnJet.K n g)) a‖ ≤ 22 * ‖deriv (ReturnJet.K n g) a‖ ^ 2) ∧
    (∀ {c : ℂ} {K : Set ℂ}, ReturnJet.finiteCritical c → c ∉ centers → IsCompact K →
      ∃ δ : ℝ, 0 < δ ∧ Julia.SmallPreimages c K δ ∧
        ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ y ∈ K, ∀ S, IsPreconnected S →
          MapsTo (fun z => (quad c)^[n] z) S (ball y δ) →
            ∀ x ∈ S, ∀ z ∈ S, dist x z < ε) := by
  refine ⟨fun hs hv => ⟨hs.nonzero hv, hs.bound hv, hs.normalized hv⟩, fun hf hc hK => ?_⟩
  obtain ⟨δ, hδ, hsp⟩ := Julia.compact_shrinking hf hc hK
  exact ⟨δ, hδ, hsp, fun ε hε => hsp.pull hε⟩

/-- **Hyperbolic component center uniqueness, uniformizing surjection, and `Landing.Base` passage:** -/
public theorem uniformization_unique_component_center_and_passage :
    (∀ U : ↑components, ∃! a : ℂ, a ∈ U.val ∧ critical (period U - 1) a = 0) ∧
    (∀ {n : ℕ} {a : ℂ} {U : ↑components} (b : Branch a n 1),
      a ∈ U.val → period U = n + 1 → b.g '' ball 0 1 = U.val) ∧
    (∀ {c : ℂ} {q : ℕ}, Renorm.Landing.Base c q →
      ∃ b R d, Renorm.Landing.Passage c b R d) := by
  refine ⟨fun U => ?_, fun b ha hp => b.onto ha hp, fun hb => hb.passage⟩
  obtain ⟨a, ha, hza⟩ := component_center U
  exact ⟨a, ⟨ha, hza⟩, fun y ⟨hy, hzy⟩ => center_unique hy ha hzy hza⟩

end
end MandelbrotArea.Periods.QuadTransferUniformReturnRateOmissionsBridge
