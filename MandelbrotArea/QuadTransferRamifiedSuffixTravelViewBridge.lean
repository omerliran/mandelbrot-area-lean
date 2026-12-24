module

public import MandelbrotArea.QuadTransferRamifiedSamplesIsolatedDelayBridge
public import MandelbrotArea.RamifiedSuffix
public import MandelbrotArea.RamifiedSuffixRadius
public import MandelbrotArea.RamifiedTravel
public import MandelbrotArea.RamifiedUniform
public import MandelbrotArea.RamifiedView

/-!
# Pass 91: Suffix-Radius Hierarchy, `Travel` Propagation, `Uniform` Exterior Gap, and `View` Observations

Bridges prebuilt `RamifiedSuffixRadius`, `RamifiedTravel`, `RamifiedUniform`, `RamifiedView`,
and `RamifiedSuffix` onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_suffix_radius_hierarchy`: monotonicity of `radius`, `Stops` period
   uniqueness, suffix inheritance `Stops.inherit`, strict jump at `n - period H + 1`, and
   full-period characterization `reach < radius 1 → period H = n`.
2. `coreExceptional_full_period_stopping_radius_lock`: on `InfiniteReturns ∩ coreExceptional`,
   small bounded-derivative precritical stoppings with `reach < radius 1` simultaneously satisfy
   `period H = q + 1`, `radius 1 ≤ (1 + ε) * reach`, and holomorphic continuation `Pull c R q f`
   across every intermediate radius `R ∈ (reach, radius 1)`.
3. `infiniteReturns_travel_propagation`: packages `RamifiedTravel.travel` and `compare_disk`
   on `InfiniteReturns`.
4. `ramified_uniform_exterior_gap_and_apart`: packages `RamifiedUniform.uniform_gap` and
   `RamifiedUniform.uniform` (`ApartOn M r`).
5. `infiniteReturns_view_marked_and_anchor_observations`: packages `RamifiedView.observations_marked`
   and `RamifiedView.observations` producing uniform `Link` balls on `InfiniteReturns`.
6. `ramified_suffix_earlier_size_and_last_bound`: packages `RamifiedSuffix.earlier_size` and
   `RamifiedSuffix.last_bound`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedSuffixTravelViewBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Schottky

/-- **Complete suffix-radius hierarchy for precritical stoppings on `Renorm.InfiniteReturns`:** -/
public theorem infiniteReturns_suffix_radius_hierarchy {c z : ℂ} {n : ℕ} {H : ↑components}
    (hinf : Renorm.InfiniteReturns c) (hz : (quad c)^[n] z = 0) (hstop : Stops c z n H) :
    (∀ {i j : ℕ}, i ≤ j → j < n → Ramified.radius c z n i ≤ Ramified.radius c z n j) ∧
    (∀ {G : ↑components}, Stops c z n G → period H = period G) ∧
    (∀ {j : ℕ}, j + period H ≤ n → Stops c ((quad c)^[j] z) (n - j) H) ∧
    (1 < period H → reach c z n < Ramified.radius c z n (n - period H + 1)) ∧
    (reach c z n < Ramified.radius c z n 1 → period H = n) :=
  ⟨fun hij hjn ↦ Ramified.monotone_radius hz hinf.exceptional_mem.2 hij hjn,
   fun hG ↦ Ramified.unique_period hinf hz hstop hG,
   fun hj ↦ hstop.inherit hinf hz hj,
   fun hp ↦ hstop.jump hp,
   fun hr ↦ hstop.full hinf hz hr⟩

/-- **Full-period stopping radius lock and intermediate continuation on `InfiniteReturns ∩ coreExceptional`:** -/
public theorem coreExceptional_full_period_stopping_radius_lock {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {q : ℕ} {z : ℂ} {H : ↑components}, 0 < q → ‖z‖ < r →
      (quad c)^[q + 1] z = 0 → ‖mulAt c z (q + 1)‖ ≤ A → Stops c z (q + 1) H →
      reach c z (q + 1) < Ramified.radius c z (q + 1) 1 →
      period H = q + 1 ∧
      Ramified.radius c z (q + 1) 1 ≤ (1 + ε) * reach c z (q + 1) ∧
      ∀ {R : ℝ}, reach c z (q + 1) < R → R < Ramified.radius c z (q + 1) 1 →
        ∃ f, Pull c R q f ∧ f c = quad c z ∧ f (central H) = (central H).val := by
  obtain ⟨r, hr, hfc⟩ := Ramified.first_change hinf hc.2.2.2.2.2.2 hA hε
  refine ⟨r, hr, fun {q z H} hq hlt hz hmul hstop hgt ↦ ?_⟩
  exact ⟨hstop.full hinf hz hgt,
    hfc (by omega) hlt hz hmul,
    fun hR1 hR2 ↦ hstop.longer hinf hz hq hR1 hR2⟩

/-- **`RamifiedTravel` disk propagation of `comparable` and `‖mulAt‖` on `Renorm.InfiniteReturns`:** -/
public theorem infiniteReturns_travel_propagation {L A B : ℝ}
    (hL : 0 ≤ L) (hA : 0 < A) (hB : 1 ≤ B) :
    (∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {R D r : ℝ} {f}, Pull c R n f → 0 < D →
      r + 5 * D ≤ R → r ≤ D * L → comparable c (f c) n B →
      ∀ x ∈ closedBall c r, comparable x (f x) n K) ∧
    (∃ A' B' : ℝ, 0 < A' ∧ 1 ≤ B' ∧ ∀ {c y : ℂ} {n : ℕ} {R D r : ℝ} {f},
      Renorm.InfiniteReturns c → 0 < n → Pull c R n f → 0 < D → r + 7 * D ≤ R → R ≤ L * D →
      comparable c (f c) n B → ‖mulAt c (f c) n‖ ≤ A → y ∈ closedBall c r →
      comparable y (f y) n B' ∧ ‖mulAt y (f y) n‖ ≤ A') := by
  obtain ⟨A', B', hA', hB', htr⟩ := Ramified.travel hL hA hB
  exact ⟨Ramified.compare_disk L hB,
    A', B', hA', hB', fun hinf hn hf hD h7 hR hcomp hmul hy ↦
      htr hinf.exceptional_mem.2 hn hf hD h7 hR hcomp hmul hy⟩

/-- **Uniform exterior gap for `Regular` disks reaching `a ∉ M` and `ApartOn M r` (`RamifiedUniform`):** -/
public theorem ramified_uniform_exterior_gap_and_apart :
    (∀ {a : ℂ} {r : ℝ}, a ∉ M → 0 < r →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {c z : ℂ} {R : ℝ} {n : ℕ}, c ∈ M → 0 < n →
        dist c a + r ≤ R → Regular c z n R → δ ≤ ‖z‖) ∧
    (∀ {r : ℝ}, 0 < r → ApartOn M r) :=
  ⟨fun ha hr ↦ Ramified.uniform_gap ha hr, fun hr ↦ Ramified.uniform hr⟩

/-- **`RamifiedView` uniform `Link`-ball observations for both `Marked.Based` and `clear` stoppings:** -/
public theorem infiniteReturns_view_marked_and_anchor_observations {A B L : ℝ}
    (hA : 0 < A) (hB : 1 ≤ B) (hL : 1 ≤ L) :
    (∃ A' B' : ℝ, 0 < A' ∧ 1 ≤ B' ∧ ∀ {c a d z : ℂ} {n : ℕ} {H : ↑components} {R : ℝ},
      Renorm.InfiniteReturns c → Segment c a d L → Slow c z n A B →
      Stops c z n H → (central H).val = a → 3 * ‖d‖ ≤ R / 2 → R ≤ 1 →
      (∃ f, Pull a R (period H - 1) f ∧ f a = a) →
      ∃ q b f, n = q + 1 + b ∧ period H = q + 1 ∧ Marked.Based a R q f ∧
        ∀ y ∈ ball (a + d) (‖d‖ / 8), ∃ u v, f y = quad y v ∧ Link y u v q b A' B') ∧
    (∃ A' B' : ℝ, 0 < A' ∧ 1 ≤ B' ∧ ∀ {c a d z : ℂ} {n : ℕ} {H : ↑components} {R : ℝ},
      Renorm.InfiniteReturns c → Segment c a d L → Slow c z n A B →
      Stops c z n H → (central H).val = a → 3 * ‖d‖ ≤ R / 2 → R ≤ 1 →
      clear a R (period H - 1) →
      ∃ q b f, n = q + 1 + b ∧ period H = q + 1 ∧ Rigidity.Anchor a R q f ∧
        ∀ y ∈ ball (a + d) (‖d‖ / 8), ∃ u v, f y = quad y v ∧ Link y u v q b A' B') :=
  ⟨Ramified.observations_marked hA hB hL, Ramified.observations hA hB hL⟩

/-- **`RamifiedSuffix` critical-orbit lower bound (`earlier_size`) and `centerDerivative` ceiling (`last_bound`):** -/
public theorem ramified_suffix_earlier_size_and_last_bound :
    (∀ {a x z : ℂ} {q : ℕ} {R ε K : ℝ} {f : ℂ → ℂ},
      Rigidity.Anchor a R q f → NoShort a q → gapCost 4096 < R * ‖centerDerivative a q‖ →
      0 < ε → ε ≤ 1 / 2 → 1 ≤ K → 10 ^ 98 * (10 ^ 121 * K ^ 2 / ε) * dist x a < R →
      Outside x q ε → f x = quad x z → ∀ i < q, K * ‖z‖ ≤ ‖critical i x‖) ∧
    (∀ {L A : ℝ}, 0 ≤ L → 0 < A →
      ∃ W : ℝ, 0 < W ∧ ∀ {c a x w : ℂ} {q : ℕ} {R : ℝ} {f},
        Renorm.InfiniteReturns c → 0 < R → R ≤ 1 → Pull a R q f → f a = a →
        x ≠ a → 64 * dist x a ≤ Marked.windowRadius R → dist c a ≤ L * dist x a →
        f x = quad x w → comparable x w (q + 1) 1 → ‖mulAt x w (q + 1)‖ ≤ A →
        dist c a * ‖centerDerivative a q‖ ≤ W) :=
  ⟨fun h w hi t u b d o m ↦ Ramified.earlier_size h w hi t u b d o m,
   fun hL hA ↦ let ⟨W, hW, hlb⟩ := Ramified.last_bound hL hA
     ⟨W, hW, fun hinf hR hR1 hf hfa hxa h64 hca hfx hcomp hmul ↦
       hlb hinf.exceptional_mem.2 hR hR1 hf hfa hxa h64 hca hfx hcomp hmul⟩⟩

end
end MandelbrotArea.Periods.QuadTransferRamifiedSuffixTravelViewBridge
