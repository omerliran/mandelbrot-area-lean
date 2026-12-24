module

public import MandelbrotArea.QuadTransferSpanUniversalWallTransferBridge
public import MandelbrotArea.TransportCoverage
public import MandelbrotArea.TransportEstimate

/-!
# Pass 99: Transport Coverage, Quadratic-Like Chart Cost Ceilings, Hyperbolic Center Location, Light Taylor Control, and Rigidity Anchor Transport Estimates

Bridges the prebuilt `Transport*` family (`TransportCost`, `TransportCoverage`, `TransportDepth`,
`TransportEstimate`, `TransportLocation`, `TransportSlope`, `TransportStep`, `TransportTaylor`,
`TransportTest`, `TransportUniform`) onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_transport_chains_isolated_periods_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting infinitely many bounded-score period-`(n + 1)`
   hyperbolic components, bounded-derivative `Chain`+`PrefixTest` returns, bounded-derivative
   `Isolated`+`PrefixTest` returns, or `DeepReturn`s.
2. `coreExceptional_transport_obstruction_suite`: packages all four pointwise transport
   obstructions on `InfiniteReturns ∩ coreExceptional` (no infinitely-often `GoodReturn` or
   `DeepReturn`, eventual unbounded hyperbolic-component score, eventual exclusion of
   bounded-derivative `Chain`+`PrefixTest` and `Isolated`+`PrefixTest`).
3. `coreExceptional_quadraticLike_chart_cost_ceiling`: packages `Translation.failure` with
   `Translation.upper_cost` on `coreExceptional`: eventually every quadratic-like return chart
   with `0 ∈ filled ((quad a)^[n+1]) U` satisfies
   `‖deriv ψ 0‖ * ‖signedSum a n‖ ^ 2 ≤ 640 * ‖critical n a‖ * Translation.cost a ‖signedSum a n‖ (n + 1)`,
   and whenever `‖signedSum a n‖ ≤ weights a n` this strengthens to
   `‖deriv ψ 0‖ * ‖signedSum a n‖ ^ 2 ≤ 2560 * ‖critical n a‖ * (weights a n) ^ 2`.
4. `transport_prefixTest_hyperbolic_center_and_comparison`: packages `PrefixTest.center`,
   `PrefixTest.comparison`, `PrefixTest.small`, and `Target.bounded` (`‖dyn a (n+1)‖ ≤ 65`).
5. `transport_light_taylor_and_derivative_bound`: packages `Light.total`, `Light.end_small`,
   `Light.taylor`, `Light.nonzero`, and `ChainControl.derivative` (`‖dyn c n‖ ≤ 8 * ‖dyn a n‖`).
6. `rigidity_anchor_transport_estimate_package`: packages `Rigidity.Anchor.{closed, first,
   at_base, transport_bound, transport_ne, estimate}` giving the uniform phase-value derivative
   bound `dist c a * ‖centerDerivative a n‖ ≤ 4 * max 1 (phaseValue c n (g c))` whenever
   `4000000 * (n + 1 : ℝ) ^ 2 * dist c a ≤ r`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferTransportCoverageAnchorBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.RealBounds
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

/-- **Zero-area elimination of transport-covered loci inside `InfiniteReturns`:**
Parameters in `InfiniteReturns` admitting infinitely many bounded-score period-`(n + 1)`
components, bounded-derivative `Chain`+`PrefixTest` returns, bounded-derivative
`Isolated`+`PrefixTest` returns, or `DeepReturn`s all lie in `Ample` and hence have
Lebesgue measure zero. -/
public theorem infiniteReturns_transport_chains_isolated_periods_null :
    volume {a : ℂ | Renorm.InfiniteReturns a ∧
      ((∃ L : ℝ, 0 < L ∧ ∃ᶠ n in atTop,
          ∃ C : ↑components, period C = n + 1 ∧ Periods.score a C ≤ L) ∨
       (∃ L : ℝ, 0 < L ∧ ∃ᶠ n in atTop, ‖dyn a (n + 1)‖ ≤ L ∧
          ∃ f R, Chain a n f ∧ ‖dyn a n‖ * ‖deriv f 0‖ = R ∧ PrefixTest a n R) ∨
       (∃ L : ℝ, 0 < L ∧ ∃ᶠ n in atTop, ‖dyn a (n + 1)‖ ≤ L ∧
          ∃ R, Isolated a n R ∧ PrefixTest a n R) ∨
       (∃ᶠ n in atTop, DeepReturn a n))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro a ⟨hinf, hdisj⟩
  refine ⟨hinf, ?_⟩
  rcases hdisj with ⟨L, hL, hper⟩ | ⟨L, hL, hch⟩ | ⟨L, hL, hiso⟩ | hdeep
  · exact Translation.by_periods hL hper
  · exact Translation.via_chains hinf hL hch
  · exact Translation.isolated hinf hL hiso
  · exact (Translation.levels (hdeep.mono fun _ h => Translation.of_deep_return h)).2.2

/-- **Pointwise transport obstruction suite on `InfiniteReturns ∩ coreExceptional`:** -/
public theorem coreExceptional_transport_obstruction_suite
    {a : ℂ} (hinf : Renorm.InfiniteReturns a) (ha : a ∈ coreExceptional) :
    (¬ ∃ᶠ n in atTop, GoodReturn a n) ∧
    (¬ ∃ᶠ n in atTop, DeepReturn a n) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop,
      ∀ C : ↑components, period C = n + 1 → L < Periods.score a C) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn a (n + 1)‖ ≤ L →
      ∀ f R, Chain a n f → ‖dyn a n‖ * ‖deriv f 0‖ = R → ¬ PrefixTest a n R) ∧
    (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn a (n + 1)‖ ≤ L →
      ∀ R, Isolated a n R → ¬ PrefixTest a n R) := by
  have hna : ¬ Ample a := ha.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hgood
    exact hna (Translation.levels hgood).2.2
  · intro hdeep
    exact hna (Translation.levels (hdeep.mono fun _ h => Translation.of_deep_return h)).2.2
  · intro L hL
    by_contra h
    rw [Filter.not_eventually] at h
    apply hna (Translation.by_periods hL ?_)
    exact h.mono fun n hn => by
      push Not at hn
      exact hn
  · intro L hL
    by_contra h
    rw [Filter.not_eventually] at h
    apply hna (Translation.via_chains hinf hL ?_)
    exact h.mono fun n hn => by
      push Not at hn
      exact hn
  · intro L hL
    by_contra h
    rw [Filter.not_eventually] at h
    apply hna (Translation.isolated hinf hL ?_)
    exact h.mono fun n hn => by
      push Not at hn
      exact hn

/-- **Quadratic-like chart cost ceiling on `coreExceptional`:**
Packages `Translation.failure` together with `Translation.upper_cost` for every
`a ∈ coreExceptional`. -/
public theorem coreExceptional_quadraticLike_chart_cost_ceiling
    {a : ℂ} (ha : a ∈ coreExceptional) :
    ∀ᶠ n in atTop, ∀ U V φ ψ, QuadraticLike ((quad a)^[n + 1]) U V →
      0 ∈ filled ((quad a)^[n + 1]) U → Charts a n U V φ ψ →
      ‖deriv ψ 0‖ * ‖signedSum a n‖ ^ 2 ≤
        640 * ‖critical n a‖ * Translation.cost a ‖signedSum a n‖ (n + 1) ∧
      (‖signedSum a n‖ ≤ weights a n →
        ‖deriv ψ 0‖ * ‖signedSum a n‖ ^ 2 ≤
          2560 * ‖critical n a‖ * (weights a n) ^ 2) := by
  have hna : ¬ Ample a := ha.2.2.2.2.2.2
  filter_upwards [Translation.failure hna] with n hn U V φ ψ hql h0 hch
  have hbase := hn U V φ ψ hql h0 hch
  refine ⟨hbase, fun hsw => hbase.trans ?_⟩
  have hup := Translation.upper_cost hsw
  have hcrit : 0 ≤ ‖critical n a‖ := norm_nonneg _
  nlinarith

/-- **Hyperbolic component location, comparison, and target derivative bound:**
Packages `PrefixTest.center`, `PrefixTest.comparison`, `PrefixTest.small`, and
`Target.bounded`. -/
public theorem transport_prefixTest_hyperbolic_center_and_comparison
    {a : ℂ} {n : ℕ} {R : ℝ} {f : ℂ → ℂ}
    (h : PrefixTest a n R) (e : critical n a ≠ 0) (hg : Chain a n f)
    (rad : ‖dyn a n‖ * ‖deriv f 0‖ = R) :
    640 * ‖critical n a‖ ≤ R ∧
    Comparison a n (Return.radius a n) 8 ∧
    (∃ C : ↑components, period C = n + 1 ∧ dist a (central C).val ≤ Return.radius a n ∧
      Periods.score a C ≤ (48 * ‖dyn a (n + 1)‖) ^ 2) ∧
    (∀ {U V : Set ℂ} {φ ψ : ℂ → ℂ}, Charts a n U V φ ψ → U ⊆ V →
      640 * ‖critical n a‖ ≤ ‖deriv ψ 0‖ →
      0 ∈ filled ((quad a)^[n + 1]) U → IsCompact (filled ((quad a)^[n + 1]) U) →
      ‖dyn a (n + 1)‖ ≤ 65) := by
  exact ⟨h.small, h.comparison e hg rad, h.center e hg rad,
    fun hc hs hl h0 hk => Target.bounded hc hs hl h0 hk⟩

/-- **Light transport Taylor linearization and uniform derivative bound:**
Packages `Light.total`, `Light.end_small`, `Light.nonzero`, `Light.taylor`, and
`ChainControl.derivative`. -/
public theorem transport_light_taylor_and_derivative_bound
    {a c : ℂ} {n : ℕ} {T S : ℝ} {f : ℂ → ℂ}
    (P : Light a n T S) (h : Chain a n f) (vt : ‖c - a‖ < T * ‖deriv f 0‖)
    (q : ‖signedSum a n‖ = S) :
    T * weights a n ≤ 1 / 160 ∧
    T * S ≤ 1 / 160 ∧
    (∀ i < n, critical i c ≠ 0) ∧
    ‖critical n c - critical n a - deriv (critical n) a * (c - a)‖ ≤
      7 / 32 * ‖dyn a n‖ * ‖deriv f 0‖ * T * S ∧
    ‖dyn c n‖ ≤ 8 * ‖dyn a n‖ :=
  ⟨P.total, P.end_small, fun _ hi => P.nonzero h vt hi,
   P.taylor h vt q, ChainControl.derivative h P.delta P.total vt⟩

/-- **Rigidity `Anchor` transport estimate package:**
Packages `Anchor.{closed, first, at_base, transport_bound, transport_ne, estimate}`
yielding the uniform phase-value derivative bound on `ball a (innerRadius r n)`. -/
public theorem rigidity_anchor_transport_estimate_package
    {a : ℂ} {r : ℝ} {n : ℕ} {g : ℂ → ℂ} (h : Anchor a r n g) :
    critical n a = 0 ∧
    (∀ i < n, critical i a ≠ 0) ∧
    transport a r n g a = r * centerDerivative a n / 2 ∧
    (∀ t ∈ ball a r, ‖transport a r n g t‖ ≤ 36 ^ (n + 1)) ∧
    (∀ t ∈ ball a (innerRadius r n), transport a r n g t ≠ 0) ∧
    (∀ c : ℂ, 4000000 * (n + 1 : ℝ) ^ 2 * dist c a ≤ r →
      dist c a * ‖centerDerivative a n‖ ≤ 4 * max 1 (phaseValue c n (g c))) :=
  ⟨h.closed, h.first, h.at_base, fun t ht => h.transport_bound t ht,
   fun t ht => h.transport_ne t ht, fun _ hu => h.estimate hu⟩

end
end MandelbrotArea.Periods.QuadTransferTransportCoverageAnchorBridge
