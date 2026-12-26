module

public import MLC.WrA
public import MLC.SatWordComp

public section

/-!
# Weak periodic returns from unbounded satellite records

The record estimates are relative to the conformal radius of the parent.
Applying the inverse multiplier chart on this scale gives a cycle in the
single map picked out by the itinerary.
-/

open Set Filter Topology Metric MLC
open scoped Real

namespace MandelbrotArea.Kurik

variable {T : TuningData} {rot : T.P → ℝ} {θ C κ : ℝ} {p₀ : ℕ}

/-- Both factors in the record bounds tend to zero, independently of the word. -/
private theorem record_factors (hθ : 0 < θ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      (p : ℝ) ^ (-(1 / 5) : ℝ) < δ ∧ C / ⌊(p : ℝ) ^ (θ / 2)⌋₊ < δ := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have t₁ : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1 / 5) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp cast
  have td : Tendsto (fun p : ℕ => (⌊(p : ℝ) ^ (θ / 2)⌋₊ : ℝ)) atTop atTop :=
    cast.comp (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (half_pos hθ)).comp cast))
  exact eventually_atTop.1 ((t₁.eventually (gt_mem_nhds hδ)).and
    ((td.const_div_atTop C).eventually (gt_mem_nhds hδ)))

/-- At arbitrarily large records we can approximate the parameter in units
of the parent conformal radius, uniformly over the choice of its chart. -/
theorem relative_record (hθ : 0 < θ) (hrec : Wr.RecordW T rot θ C p₀)
    {b : M} {l : ℕ → T.P} (hit : T.Itin b l) (hsat : ∀ n, T.satellite (l n))
    (hu : ∀ B, ∃ n, B < T.period (l n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ ψ, Unif ψ (T.main (T.pre l n)) (T.center (T.pre l n)) →
      ‖(b : ℂ) - T.root (T.pre l (n + 1))‖ < δ * ‖deriv ψ 0‖ := by
  obtain ⟨P, hP⟩ := record_factors hθ hδ C
  obtain ⟨n, hn, hp, hr⟩ := exists_record hu 1 (max p₀ P)
  obtain ⟨hp₀, hp'⟩ := max_le_iff.mp hp
  obtain ⟨ha, hb⟩ := hP _ hp'
  refine ⟨n, hn, fun ψ hψ => ?_⟩
  have hs := koebe.deriv_pos hψ.diff hψ.inj
  obtain ⟨h₁, h₂⟩ := hrec l hsat n hn hp₀ (fun k hk => (hr k hk).le) ψ hψ
  by_cases hc : (T.period (l (n - 1)) : ℝ) < (T.period (l n) : ℝ) ^ θ ∨
      (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|
  · exact (h₁ hc b (hit (n + 1))).trans_lt (mul_lt_mul_of_pos_right ha hs)
  · push Not at hc
    let r := T.comp (T.pre l (n + 1)) ⟨1 / 4, quarter_mem_M⟩
    have h := mul_lt_mul_of_pos_right hb hs
    rw [div_mul_eq_mul_div] at h
    exact (h₂ hc b (hit (n + 1)) r (mem_range_self _)).trans_lt h

/-- A multiplier near the unit circle gives the requested positive return.
At `μ = 1` the orbit can have a smaller exact period. -/
private theorem cycle_at_chart {n : ℕ} {ψ : ℂ → ℂ} (W : FinOrb.Comp κ ψ n)
    (hκ : 0 < κ) {μ : ℂ} (hμ : ‖μ‖ < 1 + κ) {ε : ℝ} (hε : ‖μ‖ < 1 + ε) :
    ∃ (q : ℕ) (z : ℂ), 0 < q ∧ (MLC.f (ψ μ))^[q] z = z ∧
      ‖deriv (MLC.f (ψ μ))^[q] z‖ < 1 + ε := by
  by_cases h : μ = 1
  · subst μ
    obtain ⟨q, _, z, _, _, _, hm, D⟩ := W.root hκ
    exact ⟨q, z, D.pos, D.fix, by rw [D.mult, hm]; simpa using hε⟩
  · obtain ⟨γ, _, hg⟩ := W.continues hκ hμ h
    have D := hg.self_of_nhds
    exact ⟨n, γ μ, D.pos, D.fix, by rwa [D.mult]⟩

/-- Unbounded relative periods of a satellite itinerary yield periodic
returns with arbitrarily small upper multiplier excess in the same map.
The chart rotation and the rotation used to split the record bounds are
allowed to differ. -/
theorem cycles_of_records (F : SizeFacts T) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    {ψ : List T.P → ℂ → ℂ} {V : List T.P → T.P → ℂ → ℂ}
    {ρ : T.P → ℝ} {εF : ℝ}
    (hW : ∀ w, (∀ i ∈ w, T.satellite i) → SatFam.WordChart T κ w (ψ w))
    (hR : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i →
      T.root (w ++ [i]) = ψ w (Chart.e (ρ i)) ∧
      AMap.SatCore κ εF (ψ w) (ψ (w ++ [i])) (T.wordPeriod w) (T.period i)
        (Chart.e (ρ i)) (V w i))
    (hθ : 0 < θ) (hrec : Wr.RecordW T rot θ C p₀)
    {b : M} {l : ℕ → T.P} (hit : T.Itin b l) (hsat : ∀ n, T.satellite (l n))
    (hu : ∀ B, ∃ n, B < T.period (l n)) :
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℂ), 0 < n ∧ (MLC.f b)^[n] z = z ∧
      ‖deriv (MLC.f b)^[n] z‖ < 1 + ε := by
  obtain ⟨A, hA, bounds, _, _⟩ := Chart.lemma_2_2 koebe hκ
  have hA₀ := one_pos.trans_le hA
  have hw (n : ℕ) : ∀ i ∈ T.pre l n, T.satellite i := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    exact hsat k
  have he (n : ℕ) : T.pre l (n + 1) = T.pre l n ++ [l n] := by
    rw [T.pre_add]
    simp [TuningData.pre]
  intro ε hε
  have hδ : 0 < min (1 / A) (ε / A) :=
    lt_min (div_pos one_pos hA₀) (div_pos hε hA₀)
  obtain ⟨n, hn, hsmall⟩ := relative_record hθ hrec hit hsat hu hδ
  have W := hW _ (hw n)
  have hchart : Chart.IsChart κ (ψ (T.pre l n)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [he]
    exact (hR _ _ (hw k) (hsat k)).2.chart
  obtain ⟨hs, _, hdist, hcover, _⟩ := bounds _ hchart
  have unif : Unif (ψ (T.pre l n)) (T.main (T.pre l n)) (T.center (T.pre l n)) :=
    ⟨hchart.diff.mono (ball_subset_ball (by linarith [hκ.1])), W.inj, W.image,
      SatFam.center_eq F W⟩
  have near := hsmall _ unif
  rw [he, (hR _ _ (hw n) (hsat n)).1] at near
  let ξ := Chart.e (ρ (l n))
  have hξ : ‖ξ‖ = 1 := Chart.norm_e _
  have hball : (b : ℂ) ∈ ball (ψ (T.pre l n) ξ) (‖deriv (ψ (T.pre l n)) 0‖ / A) := by
    rw [mem_ball_iff_norm]
    refine near.trans_le ?_
    have h := mul_le_mul_of_nonneg_right (min_le_left (1 / A) (ε / A)) hs.le
    rwa [div_mul_eq_mul_div, one_mul] at h
  obtain ⟨μ, hμ, hEq⟩ := hcover ξ hξ hball
  rw [mem_ball_iff_norm] at hμ
  have hnear := near.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
  rw [← hEq, div_mul_eq_mul_div, lt_div_iff₀ hA₀, mul_comm _ A] at hnear
  have hclose : ‖μ - ξ‖ < ε :=
    (hdist ξ μ hξ hμ.le).trans_lt ((div_lt_iff₀ hs).mpr hnear)
  have hnorm := norm_add_le (μ - ξ) ξ
  rw [sub_add_cancel, hξ] at hnorm
  rw [← hEq]
  exact cycle_at_chart W.comp hκ.1 (μ := μ) (by linarith [hκ.1]) (by linarith)

end MandelbrotArea.Kurik
