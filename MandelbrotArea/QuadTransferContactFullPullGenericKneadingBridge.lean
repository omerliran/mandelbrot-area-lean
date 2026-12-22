module

public import MandelbrotArea.QuadTransferCriticalCubicDistortionDyadicBridge
public import MandelbrotArea.ContactCoverage
public import MandelbrotArea.EndpointCoverage
public import MandelbrotArea.FoldCoverage
public import MandelbrotArea.FourthCoverage
public import MandelbrotArea.FullPullCoverage
public import MandelbrotArea.GenericCoverage
public import MandelbrotArea.JuliaCoverage
public import MandelbrotArea.KneadingCoverage

/-!
# Pass 112: Contact, Endpoint, Fold, Fourth, FullPull, Generic, Julia & Kneading Coverage Bridge

Bridges eight prebuilt coverage modules (`ContactCoverage`, `EndpointCoverage`, `FoldCoverage`,
`FourthCoverage`, `FullPullCoverage`, `GenericCoverage`, `JuliaCoverage`, `KneadingCoverage`)
onto `Renorm.InfiniteReturns`, `frontier M`, `Landing.influence`, and `coreExceptional`:

1. `contact_fourth_fullPull_julia_null`: zero-area elimination of `LocalSize.{local_coverage, check_coverage}`,
   `Punctures.{fourth_coverage, fourth_finite}`, `FullPull.coverage`, and `Julia.coverage`.
2. `coreExceptional_contact_fourth_julia_obstructions`: simultaneous pointwise `LocalSize.failure`,
   `Punctures.neighbors`, and `Julia.obstruction` on `coreExceptional \ attracting`.
3. `coreExceptional_fullPull_for_preimages_and_competition`: simultaneous `FullPull.for_preimages`
   and `FullPull.competition` (`Both c z _ N ε` forcing) on `coreExceptional ∩ InfiniteReturns`.
4. `coreExceptional_fold_records_and_endpoint_loss_divergence`: universal `Folds.records`
   multi-encounter forcing on `coreExceptional ∩ InfiniteReturns` paired with real-slice
   `Rigidity.loss_diverges` on `coreExceptional`.
5. `boundaryCoverage_allHits_generic_null_and_coreExceptional_disjoint`: dense `Gδ` generic
   boundary set `BoundaryCoverage.allHits f d` has zero planar area, lies in `frontier M` with
   non-summable `Landing.influence`, and is disjoint from `coreExceptional`.
6. `kneading_levels_frontier_divergence_and_coreExceptional_exclusion`: every `Kneading.Levels b x`
   places `(x : ℂ)` in `exceptional ∩ frontier M` with `PrimitiveInfinite x`, non-summable
   `Landing.influence`, cofinite center accumulation, and `(x : ℂ) ∉ coreExceptional`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferContactFullPullGenericKneadingBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.LocalSize
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.BoundaryCoverage
open MandelbrotArea.Rigidity

/-- **Zero-area elimination of `Contact`, `Fourth`, `FullPull`, and `Julia` coverage loci:** -/
public theorem contact_fourth_fullPull_julia_null :
    volume {c : ℂ |
      (c ∉ attracting ∧
        ((∃ B L : ℝ, 1 ≤ B ∧ 0 < L ∧ ∃ᶠ n in atTop, ∃ (R : ℝ) (a : ℂ), 0 < R ∧ a ∈ ball c R ∧
            critical n a = 0 ∧ dist c a * R ≤ L * (R ^ 2 - dist c a ^ 2) ∧
            ∀ z ∈ sphere c R, ‖dyn z (n + 1)‖ ≤ B) ∨
         (∃ B : ℝ, 1 ≤ B ∧ ∃ᶠ n in atTop, ∃ r, 0 < r ∧ LocalSize.passes c n r ∧
            LocalSize.price c (n + 1) (2 * r) ≤ B) ∨
         (∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
            Punctures.Apart H (δ * dist c (central H).val)))) ∨
      (∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∃ I : Finset (↑components), I.card = n ∧
        ∀ H ∈ I, ∃ R, 0 < R ∧ dist c (central H).val ^ 2 ≤ L * n * R ^ 2 ∧ Punctures.Apart H R) ∨
      (Renorm.InfiniteReturns c ∧ ∃ (τ L r ε : ℝ) (N : ℕ), 0 < τ ∧ τ ≤ 1 / 8 ∧ 1 ≤ L ∧ 0 ≤ r ∧ r < 1 ∧ 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → ∃ n S R i d g, Renorm.Contraction.First c R τ n S ∧
          R < δ ∧ d ≤ L * R ∧ R ≤ d * r ∧ FullPull.Stop c S n i d g ∧ ‖critical i c‖ ≤ d * r ∧
          ∀ z, quad c z = g 0 → ¬ Ramified.Landing.Both c z (i + 1) N ε) ∨
      (∃ᶠ n in atTop, Renorm.Julia.test c n)} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (⟨hna, ⟨B, L, hB, hL, hloc⟩ | ⟨B, hB, hchk⟩ | ⟨δ, hδ, h4⟩⟩ | ⟨L, hL, h4f⟩ | ⟨hinf, τ, L, r, ε, N, hτ0, hτ1, hL, hr0, hr1, hε, hfp⟩ | hjul)
  · exact LocalSize.local_coverage hna hB hL hloc
  · exact LocalSize.check_coverage hna hB hchk
  · exact Punctures.fourth_coverage hna hδ h4
  · exact Punctures.fourth_finite L hL h4f
  · exact FullPull.coverage hinf hτ0 hτ1 hL hr0 hr1 N hε hfp
  · exact (Renorm.Julia.coverage hjul).2

/-- **Simultaneous pointwise `Contact`, `Fourth`, and `Julia` obstructions on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_contact_fourth_julia_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {B : ℝ}, 1 ≤ B → ∀ᶠ n in atTop, ∀ r, 0 < r → LocalSize.passes c n r →
      B < LocalSize.price c (n + 1) (2 * r)) ∧
    (∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      ∃ G : ↑components, (period G < period H ∨ Punctures.Later (period H) (period G)) ∧
        dist (central G).val (central H).val < δ * dist c (central H).val) ∧
    (∀ᶠ n : ℕ in atTop, HasLevel c (n + 1) → ∀ i j δ, ∀ p : 0 < j, ∀ a : 0 < δ,
      Renorm.Expansion.defect i j c ≤ (Renorm.Julia.repeated i p a).choose →
      (Renorm.Julia.repeated i p a).choose_spec.2.choose ≤ n →
      ∃ k < n, ‖critical k c‖ < δ) :=
  ⟨fun hB => LocalSize.failure hna hc.2.2.2.2.2.2 hB,
   fun hδ => Punctures.neighbors hna hc.2.2.2.2.2.2 hδ,
   Renorm.Julia.obstruction hc.2.2.2.2.2.2⟩

/-- **Simultaneous `FullPull.for_preimages` and `FullPull.competition` (`Both` forcing) on `coreExceptional ∩ InfiniteReturns`:** -/
public theorem coreExceptional_fullPull_for_preimages_and_competition
    {c : ℂ} (hc : c ∈ coreExceptional) (hinf : Renorm.InfiniteReturns c) :
    (∀ {A B ε : ℝ} {N : ℕ}, 0 < A → 1 ≤ B → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z}, 0 < n → ‖z‖ < δ → Ramified.Slow c z n A B →
        Ramified.Landing.Both c z n N ε) ∧
    (∀ {τ L r ε : ℝ} {N : ℕ}, 0 < τ → τ ≤ 1 / 8 → 1 ≤ L → 0 ≤ r → r < 1 → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {n S R d}, Renorm.Contraction.First c R τ n S → R < δ →
        d ≤ L * R → R ≤ d * r →
        ∃ i g, FullPull.Stop c S n i d g ∧
          ((i < n ∧ d * r < ‖critical i c‖ ∧ ‖critical i c‖ < d) ∨
           (‖critical i c‖ ≤ d * r ∧ ∃ z, quad c z = g 0 ∧ Ramified.Landing.Both c z (i + 1) N ε))) :=
  ⟨fun hA hB hε => FullPull.for_preimages hinf hc.2.2.2.2.2.2 hA hB _ hε,
   fun hτ0 hτ1 hL hr0 hr1 hε => FullPull.competition hinf hc.2.2.2.2.2.2 hτ0 hτ1 hL hr0 hr1 _ hε⟩

/-- **Universal `Folds.records` multi-encounter forcing on `coreExceptional ∩ InfiniteReturns` and real-slice `Rigidity.loss_diverges` on `coreExceptional`:** -/
public theorem coreExceptional_fold_records_and_endpoint_loss_divergence :
    (∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, 1 < C ∧
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Contacts.Gap c H δ →
          ∃ J : Finset ℕ, m < J.card ∧ ∀ i ∈ J,
            Contacts.Folds.Encounter c c (n - 1) (C * ‖critical (n - 1) c‖) i) ∧
    (∀ {d : ℝ}, (d : ℂ) ∈ coreExceptional → ∀ K : ℝ,
      ∀ᶠ q in atTop, ∀ w : Row d q, ∃! z, Shadow d q z ∧ K < Shadow.loss w.record.root d q z) := by
  constructor
  · obtain ⟨A, hA, hrec⟩ := Contacts.Folds.records
    refine ⟨A, hA, fun hc hinf => ?_⟩
    obtain ⟨hlow, hdisj⟩ := hrec _ hinf
    exact ⟨hlow, hdisj.resolve_left hc.2.2.2.2.2.2⟩
  · exact fun {_} hd K => Rigidity.loss_diverges hd.2.2.2.2.2.2 K

/-- **Generic `BoundaryCoverage.allHits` is dense `Gδ`, has zero planar area, lies in `frontier M` with divergent `influence`, and is disjoint from `coreExceptional`:** -/
public theorem boundaryCoverage_allHits_generic_null_and_coreExceptional_disjoint
    {f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℝ}
    (hm : ∀ j, StrictMono (f j)) (hp : ∀ j n, 0 < d j n) (hu : ∀ j n, d j n ≤ 1) :
    (IsGδ (BoundaryCoverage.allHits f d) ∧ Dense (BoundaryCoverage.allHits f d)) ∧
    volume (Subtype.val '' BoundaryCoverage.allHits f d) = 0 ∧
    ∀ x ∈ BoundaryCoverage.allHits f d,
      x.val ∉ coreExceptional ∧ x.val ∈ frontier M ∧ ¬ Summable (Renorm.Landing.influence x.val) := by
  refine ⟨BoundaryCoverage.rich hm hp, BoundaryCoverage.allHits.null hm hp hu, fun x hx => ?_⟩
  have hamp : Ample x.val :=
    BoundaryCoverage.covered (hm 0) (hp 0) (hu 0) (BoundaryCoverage.allHits.visits_all hx 0)
  exact ⟨fun hc => hc.2.2.2.2.2.2 hamp, Renorm.Landing.ample_boundary hamp, Renorm.Landing.divergence hamp⟩

/-- **`Kneading.Levels` frontier/kernel divergence and `coreExceptional` exclusion:** -/
public theorem kneading_levels_frontier_divergence_and_coreExceptional_exclusion
    {b : ℕ → ℕ} {x : ℝ} (hs : Renorm.Kneading.Levels b x) :
    (x : ℂ) ∈ exceptional ∧ Renorm.PrimitiveInfinite x ∧ (x : ℂ) ∈ frontier M ∧
    ¬ Summable (Renorm.Landing.influence (x : ℂ)) ∧
    (∀ r : ℝ, 0 < r → ∃ᶠ U : ↑components in cofinite, dist (x : ℂ) (central U).val < r) ∧
    (x : ℂ) ∉ coreExceptional := by
  obtain ⟨hexc, hprim, hamp⟩ := Renorm.Kneading.coverage hs
  have hdiv : ¬ Summable (Renorm.Landing.influence (x : ℂ)) := Renorm.Landing.divergence hamp
  exact ⟨hexc, hprim, Renorm.Landing.ample_boundary hamp, hdiv,
    fun _ hr => Renorm.Landing.recurrent hdiv hr, fun hc => hc.2.2.2.2.2.2 hamp⟩

end
end MandelbrotArea.Periods.QuadTransferContactFullPullGenericKneadingBridge
