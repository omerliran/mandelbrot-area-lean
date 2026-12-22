module

public import MandelbrotArea.QuadTransferGoodWindowBoxYoccozWeakPowerBridge
public import MandelbrotArea.TerminalCoverage
public import MandelbrotArea.ThetaCoverage
public import MandelbrotArea.WeightedCuts
public import MandelbrotArea.WeightedDescent
public import MandelbrotArea.WeightedVisits

/-!
# Pass 103: Terminal & Theta Coverage Nullity, Real Obstructions, Weighted-Visit Record Coupling, and Weighted-Cuts Encounter

Bridges prebuilt `TerminalCoverage`, `ThetaCoverage`, `WeightedCuts`, `WeightedDescent`,
and `WeightedVisits` onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_theta_and_chart_coverage_null`: zero-area elimination inside
   `InfiniteReturns` of parameters satisfying either `Backward.theta_coverage` (infinitely
   many `Lands c z n ∧ c ≠ z ∧ Good c z n ∧ phaseValue c n z ≤ R`) or
   `Backward.chart_coverage` (infinitely many `chartTest c n δ`).
2. `coreExceptional_theta_and_chart_obstructions`: pointwise eventual lower bounds
   `R < phaseValue c n z` and eventual `¬ chartTest c n δ` for every `c ∈ coreExceptional`.
3. `coreExceptional_real_terminal_and_theta_obstructions`: for every real `u : ℝ` with
   `(u : ℂ) ∈ coreExceptional`, packages `RealBounds.obstruction` (eventual `Steep` point in
   every `Row u q`) and `Backward.real_obstruction` (eventual unique `Shadow` with
   `partialSum = 0 ∨ 1 ≤ theta`).
4. `coreExceptional_universal_return_weighted_visit_obstruction`: couples Pass 100's
   universal `K > 0` `PrefixTest` obstruction with `Visits.weighted` on `coreExceptional`.
5. `infiniteReturns_weighted_cuts_saving_and_encounter`: packages `saving`
   (`1 < α < 2`, uniform `Bill` bound `B ≤ C`) with `encounter` on `InfiniteReturns`.
6. `infiniteReturns_weighted_visits_first_block_and_record`: packages `Visits.first_block`
   and `Visits.weighted` on `InfiniteReturns`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferTerminalThetaWeightedVisitsBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.ReturnJet.Reciprocal
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open MandelbrotArea.Rigidity
open MandelbrotArea.Rigidity.Backward

/-- **Zero-area elimination of `theta_coverage` and `chart_coverage` loci inside `InfiniteReturns`:** -/
public theorem infiniteReturns_theta_and_chart_coverage_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ((∃ R : ℝ, 0 < R ∧ ∃ᶠ n : ℕ in atTop, ∃ z,
          Lands c z n ∧ c ≠ z ∧ Backward.Good c z n ∧ phaseValue c n z ≤ R) ∨
       (∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop, chartTest c n δ))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hdisj⟩
  refine ⟨hinf, ?_⟩
  rcases hdisj with ⟨R, hR, hth⟩ | ⟨δ, hδ, hch⟩
  · exact Backward.theta_coverage hR hth
  · exact (Backward.chart_coverage hδ hch).2

/-- **Pointwise `theta_coverage` and `chart_coverage` obstructions on `coreExceptional`:** -/
public theorem coreExceptional_theta_and_chart_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) :
    (∀ R : ℝ, 0 < R → ∀ᶠ n : ℕ in atTop, ∀ z,
      Lands c z n → c ≠ z → Backward.Good c z n → R < phaseValue c n z) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ¬ chartTest c n δ) := by
  have hna : ¬ Ample c := hc.2.2.2.2.2.2
  refine ⟨fun R hR => ?_, fun δ hδ => ?_⟩
  · by_contra h
    rw [Filter.not_eventually] at h
    apply hna (Backward.theta_coverage hR ?_)
    exact h.mono fun n hn => by
      push Not at hn
      exact hn
  · by_contra h
    rw [Filter.not_eventually] at h
    apply hna (Backward.chart_coverage hδ ?_).2
    exact h.mono fun n hn => by
      push Not at hn
      exact hn

/-- **Real-slice terminal slope and theta obstructions on `coreExceptional`:** -/
public theorem coreExceptional_real_terminal_and_theta_obstructions
    {u : ℝ} (hu : (u : ℂ) ∈ coreExceptional) :
    (∀ k : ℝ, ∀ᶠ q in atTop, ∀ r : Row u q,
      ∃ t ∈ Ioo u r.record.root, Steep k t r.record.root q) ∧
    (∀ᶠ q in atTop, Row u q → ∃! z, Shadow u q z ∧
      (Backward.partialSum u z (q - 1) = 0 ∨ 1 ≤ Backward.theta u z (q - 1))) := by
  have hna : ¬ Ample (u : ℂ) := hu.2.2.2.2.2.2
  exact ⟨fun k => RealBounds.obstruction hna k, Backward.real_obstruction hna⟩

/-- **Universal-constant deep-return `PrefixTest` + `WeightedVisits.weighted` obstruction on `coreExceptional`:** -/
public theorem coreExceptional_universal_return_weighted_visit_obstruction :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
      ∀ {w : ℕ → ℝ} {k : ℕ}, Visits.Weight w k →
      ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
        ‖critical n c‖ < δ ∧ ‖dyn c (n + 1)‖ < K ∧
        (∀ f R, Chain c n f → ‖dyn c n‖ * ‖deriv f 0‖ = R → ¬ PrefixTest c n R) ∧
        (∀ R, Visits.Isolated c n R → ¬ PrefixTest c n R) ∧
        (∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
          w j * ‖critical j c‖ < 2 * (w n * ‖critical n c‖) ∧
          w j ≤ 32 * k * (w n * ‖critical n c‖) * ‖dyn c j‖ ∧
          1 ≤ 16 * k * ‖dyn c (j + 1)‖) := by
  obtain ⟨K, hK, hret⟩ :=
    QuadTransferUniformReturnRateOmissionsBridge.coreExceptional_universal_return_prefixTest_obstruction
  refine ⟨K, hK, fun {c} hinf hc {w} {k} hw δ hδ => ?_⟩
  exact (hret hinf hc δ hδ).mono fun n ⟨hcrit, hdyn, hnc, hni⟩ =>
    ⟨hcrit, hdyn, hnc, hni, Visits.weighted hinf hw n⟩

/-- **Weighted-cuts `Saving` and `WeightedDescent.encounter` package on `InfiniteReturns`:** -/
public theorem infiniteReturns_weighted_cuts_saving_and_encounter :
    ∃ α C : ℝ, Saving α C ∧ 1 < α ∧ α < 2 ∧ 0 < C ∧
      ∀ {c : ℂ} {R τ σ : ℝ} {n : ℕ} {S : Set ℂ},
        Renorm.InfiniteReturns c → Contraction.First c R τ n S → τ ≤ 1 / 8 →
        Short σ τ →
        ∃ i ≤ n, ∃ f g v, Visit c R τ i f g v ∧
          (‖v‖ < 1 / 2 ∨ ¬ Costly c g v i R τ σ α C) := by
  obtain ⟨α, C, hsav⟩ := saving
  exact ⟨α, C, hsav, hsav.gt, hsav.lt, hsav.pos,
    fun hinf hf hτ hsh => encounter hsav hinf hf hτ hsh⟩

/-- **Weighted-visits first-block selection and strict-record package on `InfiniteReturns`:** -/
public theorem infiniteReturns_weighted_visits_first_block_and_record
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    (∀ {k n : ℕ}, 0 < k →
      (∀ i, (i + 1) * k ≤ n → 10 * ‖critical n c‖ ≤ ‖critical i c‖) →
      ∃ j ≤ n, Visits.selected c (2 * ‖critical n c‖) j ∧
        1 ≤ 32 * k * ‖critical n c‖ * ‖dyn c j‖) ∧
    (∀ {w : ℕ → ℝ} {k : ℕ}, Visits.Weight w k → ∀ n : ℕ,
      ∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
        w j * ‖critical j c‖ < 2 * (w n * ‖critical n c‖) ∧
        w j ≤ 32 * k * (w n * ‖critical n c‖) * ‖dyn c j‖ ∧
        1 ≤ 16 * k * ‖dyn c (j + 1)‖) :=
  ⟨fun hk ha => Visits.first_block hinf hk ha, fun hw n => Visits.weighted hinf hw n⟩

end
end MandelbrotArea.Periods.QuadTransferTerminalThetaWeightedVisitsBridge
