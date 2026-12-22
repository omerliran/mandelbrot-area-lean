module

public import MandelbrotArea.QuadTransferBarrierWeightInverseMassBridge
public import MandelbrotArea.InverseRadius

/-!
# Pass 52: `Pullback → InverseRadius` Bridge, `¬Ample c` Deep-Return Obstruction, and Half-A Pullback Loss Bounds

This module bridges `Renorm.Contraction.Eligible` / `Pullback` directly into
`Renorm.InverseRadius` and `Deep`, using only prebuilt `.olean` modules:

- **Unconditional `Pullback → InverseRadius` bridge:**
  1. `pullback_to_inverseRadius`: every `Pullback c 0 n r g` with `c ∈ g '' disk`
     immediately yields `InverseRadius c n r` (in particular `‖critical n c‖ < r`).
- **Unconditional `¬Ample c` obstructions via `InverseRadius.find` + `Pushforward.score_sequence`:**
  2. `inverseRadius_not_deep_of_not_ample`: on `InfiniteReturns c ∧ ¬Ample c`, for every
     `L > 0`, eventually in `n`, `‖dyn c (n + 1)‖ ≤ L` and `InverseRadius c n R` force
     `(R - ‖critical n c‖) * ‖deriv (critical n) c‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (‖dyn c n‖ * weights c n) ^ 2`.
  3. `eligible_deriv_bound_of_not_ample`: specialization of (2) to every `Pullback c 0 n r g`
     with `c ∈ g '' disk` (i.e. every `Eligible c n` witness).
- **Half B (`inf_m ‖dyn c m‖ = 0`):**
  4. `low_inverseRadius_deriv_bound_of_inf_dyn_zero_of_not_ample`: along `Low c C (n + 1)`
     (`1 ≤ C`), every `InverseRadius c n R` obeys the parameter-derivative bound of (2).
- **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`) × `InverseLoss.loss`:**
  5. `infiniteReturns_halfA_late_pullback_loss_bound`: unpacks Pass 51's late dyadic annular
     pigeonhole `Eligible c i` witness into an explicit `Pullback c 0 i r g` satisfying
     `InverseRadius c i r`, `η / (2 * ρ) ≤ ‖dyn c i‖`, `‖dyn c (i + 1)‖ < J.card / C₀`, AND
     the quantitative pullback diameter bound
     `∀ z, ‖z‖ ≤ 1 / 64 → (r - ‖critical i c‖) * dist (g z) c ≤ 6 * r ^ 2 * ρ / η`.
- **Conditional planar zero-area criteria:**
  6. `infiniteReturns_deep_inverseRadius_null`
  7. `infiniteReturns_deep_eligible_null`

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction

/-- **Unconditional `Pullback → InverseRadius` bridge:**
Every `Pullback c 0 n r g` with `c ∈ g '' disk` immediately yields `InverseRadius c n r`. -/
public theorem pullback_to_inverseRadius {c : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ}
    (hp : Pullback c 0 n r g) (hc : c ∈ g '' disk) :
    InverseRadius c n r := by
  obtain ⟨v, hv, hgv⟩ := hc
  have hr : 0 < r := hp.pos
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcrit_eq : critical n c = (r : ℂ) * v := by
    have hsol := hp.solves v hv
    rw [hgv, zero_add, ← critical_eq] at hsol
    exact hsol
  have hinside : ‖critical n c‖ < r := by
    rw [hcrit_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
    nlinarith
  refine ⟨hinside, fun z ↦ g (z / (r : ℂ)), ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [hcrit_eq, mul_div_cancel_left₀ v hrC, hgv]
  · have hzr : z / (r : ℂ) ∈ disk := by
      simp only [disk, mem_ball_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact mem_ball_zero_iff.mp hz
    have hsol := hp.solves (z / (r : ℂ)) hzr
    rw [zero_add, mul_div_cancel₀ z hrC] at hsol
    have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ w / (r : ℂ)) z :=
      analyticAt_id.div analyticAt_const hrC
    have hana : AnalyticAt ℂ (fun w : ℂ ↦ g (w / (r : ℂ))) z :=
      AnalyticAt.comp (f := fun w : ℂ ↦ w / (r : ℂ)) (g := g) (hp.ana (z / (r : ℂ)) hzr) hdiv
    exact ⟨hsol, hana⟩

/-- **Unconditional `¬Ample c` deep-return obstruction on `InverseRadius`:**
For any `L > 0`, on `InfiniteReturns c ∧ ¬Ample c`, eventually in `n`, `‖dyn c (n + 1)‖ ≤ L`
and `InverseRadius c n R` force
`(R - ‖critical n c‖) * ‖deriv (critical n) c‖ ^ 2 ≤ 4096 * ‖critical n c‖ * (‖dyn c n‖ * weights c n) ^ 2`. -/
public theorem inverseRadius_not_deep_of_not_ample {c : ℂ} {L : ℝ}
    (s : InfiniteReturns c) (hL : 0 < L) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ R : ℝ, InverseRadius c n R →
        (R - ‖critical n c‖) * ‖deriv (critical n) c‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (‖dyn c n‖ * weights c n) ^ 2 := by
  have hno : ¬∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ G : ↑components, period G = n + 1 ∧ score c G ≤ (288 * ‖dyn c (n + 1)‖) ^ 2 :=
    fun h ↦ hnot (Pushforward.score_sequence hL h)
  rw [not_frequently] at hno
  filter_upwards [hno] with n hn hdyn R hIR
  by_contra hgt
  push Not at hgt
  have hdeep : Deep c n (R - ‖critical n c‖) := hgt
  obtain ⟨G, hper, _, hsc⟩ := hIR.find hdeep (s.no_center n)
  exact hn ⟨hdyn, G, hper, hsc⟩

/-- **Unconditional `¬Ample c` obstruction on `Eligible` pullbacks:** -/
public theorem eligible_deriv_bound_of_not_ample {c : ℂ} {L : ℝ}
    (s : InfiniteReturns c) (hL : 0 < L) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ r g, Pullback c 0 n r g → c ∈ g '' disk →
        (r - ‖critical n c‖) * ‖deriv (critical n) c‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (‖dyn c n‖ * weights c n) ^ 2 := by
  filter_upwards [inverseRadius_not_deep_of_not_ample s hL hnot] with n hobs hdyn r g hp hc
  exact hobs hdyn r (pullback_to_inverseRadius hp hc)

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)` (`1 ≤ C`), every
`InverseRadius c n R` obeys the parameter-derivative upper bound. -/
public theorem low_inverseRadius_deriv_bound_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C : ℝ} (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hC : 1 ≤ C) (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∀ R : ℝ, InverseRadius c n R →
        (R - ‖critical n c‖) * ‖deriv (critical n) c‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (‖dyn c n‖ * weights c n) ^ 2 := by
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC one_pos hinf,
    inverseRadius_not_deep_of_not_ample s one_pos hnot] with n hdyn hobs hlow R hIR
  exact hobs (hdyn hlow).le R hIR

/-- **Half A × Late Annular Pullback Loss Bound (unconditional on Half A):**
In every late dyadic annulus `(ρ / 2, ρ]` from Pass 51's pigeonhole theorem, the `Eligible c i`
witness `(r, g)` satisfies `InverseRadius c i r`, `η / (2 * ρ) ≤ ‖dyn c i‖`,
`‖dyn c (i + 1)‖ < J.card / C₀`, AND for every `z` with `‖z‖ ≤ 1 / 64`,
`(r - ‖critical i c‖) * dist (g z) c ≤ 6 * r ^ 2 * ρ / η`. -/
public theorem infiniteReturns_halfA_late_pullback_loss_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
          C₀ * η < (J.card : ℝ) ∧
          ∃ i ∈ J, N ≤ i ∧ ρ / 2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ ∧
            η / (2 * ρ) ≤ ‖dyn c i‖ ∧ ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
            ∃ r g, Pullback c 0 i r g ∧ c ∈ g '' disk ∧ InverseRadius c i r ∧
              ∀ z : ℂ, ‖z‖ ≤ 1 / 64 →
                (r - ‖critical i c‖) * dist (g z) c ≤ 6 * r ^ 2 * ρ / η := by
  obtain ⟨C₀, hC₀, hpig⟩ := infiniteReturns_halfA_late_annular_pigeonhole
  refine ⟨C₀, hC₀, fun {c η} s hη hlower N {δ} hδ ↦ ?_⟩
  obtain ⟨ρ, hρ, hρδ, J, hcard, i, hiJ, hge, hel, hlo, hhi, hdyn_lb, hdyn_ub⟩ :=
    hpig s hη hlower N hδ
  obtain ⟨r, g, hp, hc⟩ := hel
  obtain ⟨v, hv, hgv⟩ := hc
  refine ⟨ρ, hρ, hρδ, J, hcard, i, hiJ, hge, hlo, hhi, hdyn_lb, hdyn_ub,
    r, g, hp, ⟨v, hv, hgv⟩, pullback_to_inverseRadius hp ⟨v, hv, hgv⟩, fun z hz ↦ ?_⟩
  have hloss := Renorm.Contraction.loss s hp hv hgv hz
  have hinv_le : ‖(dyn c i)⁻¹‖ ≤ 2 * ρ / η := by
    rw [norm_inv]
    have hinv := inv_anti₀ (by positivity : 0 < η / (2 * ρ)) hdyn_lb
    simpa [inv_div] using hinv
  calc
    (r - ‖critical i c‖) * dist (g z) c
        ≤ 3 * r ^ 2 * ‖(dyn c i)⁻¹‖ := hloss
    _ ≤ 3 * r ^ 2 * (2 * ρ / η) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 6 * r ^ 2 * ρ / η := by ring

/-- **Conditional planar zero-area criterion (`InverseRadius` + `Deep`):** -/
public theorem infiniteReturns_deep_inverseRadius_null {L : ℝ} (hL : 0 < L) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R : ℝ, InverseRadius c n R ∧ Deep c n (R - ‖critical n c‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨hs, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hnot
  obtain ⟨n, ⟨hdyn, R, hIR, hdeep⟩, hobs⟩ :=
    (hfreq.and_eventually (inverseRadius_not_deep_of_not_ample hs hL hnot)).exists
  exact hdeep.not_ge (hobs hdyn R hIR)

/-- **Conditional planar zero-area criterion (`Eligible` pullback + `Deep`):** -/
public theorem infiniteReturns_deep_eligible_null {L : ℝ} (hL : 0 < L) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ r g, Pullback c 0 n r g ∧ c ∈ g '' disk ∧ Deep c n (r - ‖critical n c‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) (infiniteReturns_deep_inverseRadius_null hL)
  rcases hc with ⟨hs, hfreq⟩
  exact ⟨hs, hfreq.mono fun n ⟨hdyn, r, g, hp, hmem, hdeep⟩ ↦
    ⟨hdyn, r, pullback_to_inverseRadius hp hmem, hdeep⟩⟩

end
end MandelbrotArea.Periods
