module

public import MandelbrotArea.QuadTransferRamifiedJumpScoreCompactBridge
public import MandelbrotArea.RamifiedLate
public import MandelbrotArea.RamifiedPeers
public import MandelbrotArea.RamifiedPartial

/-!
# Pass 89: `Patch.wait`/`misses_more` Delay Forcing, `Fast`/`Rapid` Exclusions, `Peers` Root Bounds, and `Surplus` Extension

Bridges prebuilt `RamifiedLate`, `RamifiedPause`, `RamifiedPeers`, `RamifiedPartial`,
and `RamifiedSurplus` onto `Renorm.InfiniteReturns`:

1. `ramified_patch_wait_and_misses_more`: universal `L ≥ 1` such that every thick `Patch`
   near `Initial c N η` simultaneously enforces waiting time `q + 1 + N < b` and a
   center-free disk `∀ j ≤ q + N, ∀ y ∈ ball x (dist x a / 8), critical j y ≠ 0`.
2. `infiniteReturns_large_jac_clear_stopping_forces_delay`: combines `RamifiedThick.force_patch`
   with `Patch.wait` and `Patch.misses_more` to prove that large-Jacobian clear stoppings near
   `Initial c N η` force `2 * period H + N < n` together with a center-free disk.
3. `ramified_fast_and_rapid_center_exclusion_and_order`: packages `Fast.excludes`,
   `Fast.no_hit`, `Rapid.excludes`, and `Rapid.order` near `Initial c N η`.
4. `ramified_peers_root_comparison_and_uniqueness`: unified constant `K ≥ 1` for
   `other_roots` and `compact_roots`, plus `at_most_one` fixed-point uniqueness.
5. `ramified_peers_scarce_two_hits`: packages `Ramified.scarce` (`FewHits ... 2`) for
   disjoint pullbacks on `ball x (2 * r)`.
6. `ramified_surplus_initial_extend_and_variation`: packages `Initial.extend`,
   `Ramified.variation` (`8`-Lipschitz pullback bound), and `Ramified.lift_from`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedLatePeersSurplusBridge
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

/-- **Simultaneous waiting time `q + 1 + N < b` and center-free disk for every thick `Patch` near `Initial c N η`:** -/
public theorem ramified_patch_wait_and_misses_more :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {a x c : ℂ} {q b N : ℕ} {R T η K : ℝ} {f},
      Patch a x q b R K f → Initial c N η → dist a c < η → R ≤ η → 0 < q →
      ‖a‖ ≤ 2 → T ≤ 1 → 16 * R ≤ η * T → clear a T q →
      L ≤ K → 4 * (256 * L + 2) ≤ η * K →
      q + 1 + N < b ∧
      ∀ j ≤ q + N, ∀ y ∈ ball x (dist x a / 8), critical j y ≠ 0 := by
  obtain ⟨L, hL, hwait⟩ := Patch.wait
  refine ⟨L, hL, fun {a x c q b N R T η K f} hp hinit hd hR hq ha hT h16 hcl hLK hηK ↦ ?_⟩
  have h1K : 1 ≤ K := hL.trans hLK
  have h8 : 8 ≤ η * K := by linarith
  exact ⟨hwait hp hinit hd hR hq ha hT h16 hcl hLK hηK,
    fun j hj ↦ hp.misses_more h1K hinit hd hR h8 hq ha hj⟩

/-- **Synthesis (`force_patch` + `Patch.wait` + `Patch.misses_more`): large-Jacobian clear stoppings
near `Initial c N η` force `2 * period H + N < n` and a center-free disk:** -/
public theorem infiniteReturns_large_jac_clear_stopping_forces_delay
    {A B δ η : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hη : 0 < η) :
    ∃ W L₀ : ℝ, 0 < W ∧ 1 ≤ L₀ ∧ ∀ {c z : ℂ} {n N : ℕ} {H : ↑components} {T : ℝ},
      Renorm.InfiniteReturns c → Slow c z n A B → Stops c z n H →
      Initial c N η → dist (central H).val c < η →
      δ * dist c (central H).val ≤ η → 1 < period H → ‖(central H).val‖ ≤ 2 →
      T ≤ 1 → 16 * (δ * dist c (central H).val) ≤ η * T →
      clear (central H).val (δ * dist c (central H).val) (period H - 1) →
      clear (central H).val T (period H - 1) →
      W < dist c (central H).val * jac H →
      2 * period H + N < n ∧
      ∃ x : ℂ, dist c (central H).val = L₀ * dist x (central H).val ∧
        ∀ j ≤ period H - 1 + N, ∀ y ∈ ball x (dist x (central H).val / 8), critical j y ≠ 0 := by
  obtain ⟨L, hL, hwm⟩ := ramified_patch_wait_and_misses_more
  let K : ℝ := max L (4 * (256 * L + 2) / η)
  have hLK : L ≤ K := le_max_left _ _
  have h1K : 1 ≤ K := hL.trans hLK
  have hηK : 4 * (256 * L + 2) ≤ η * K := by
    have hdiv : 4 * (256 * L + 2) / η ≤ K := le_max_right _ _
    calc 4 * (256 * L + 2) = η * (4 * (256 * L + 2) / η) := by field_simp
      _ ≤ η * K := mul_le_mul_of_nonneg_left hdiv hη.le
  obtain ⟨W, L₀, hW, hL₀, hfp⟩ := Ramified.force_patch hA hB h1K hδ hδ2
  refine ⟨W, L₀, hW, hL₀, fun {c z n N H T} hinf hslow hstop hinit hd hR hper ha hT h16 hclδ hclT hjac ↦ ?_⟩
  obtain ⟨x, q, b, f, hn, hpH, hdist, hpatch⟩ := hfp hinf hslow hstop hclδ hjac
  have hq : 0 < q := by omega
  have hqeq : period H - 1 = q := by omega
  rw [hqeq] at hclT
  obtain ⟨hwait, hmiss⟩ := hwm hpatch hinit hd hR hq ha hT h16 hclT hLK hηK
  refine ⟨by omega, x, hdist, ?_⟩
  simpa [hqeq] using hmiss

/-- **Non-return center exclusions and waiting-time bounds for `Fast` and `Rapid` orbits near `Initial c N η`:** -/
public theorem ramified_fast_and_rapid_center_exclusion_and_order :
    (∀ {x z w c : ℂ} {q b N j : ℕ} {K η : ℝ},
      Fast x z w q b K → 1 ≤ K → Initial c N η → dist x c < 3 * η →
      2 * ‖w‖ < η → j ≤ q + N → critical j x ≠ 0) ∧
    (∀ {x z w c : ℂ} {q b N i : ℕ} {K η : ℝ},
      Fast x z w q b K → 1 ≤ K → Initial c N η → (256 * K + 2) * ‖w‖ < η →
      dist x c < 3 * η → q < i → i ≤ q + N →
      (∀ y, (quad x)^[i] y = 0 → dist x (quad x w) ≤ K * dist x y) →
      ‖w‖ ≤ dist (critical i x) w) ∧
    (∀ {x w c : ℂ} {m q b N j : ℕ} {K η : ℝ},
      Rapid x w m q b K → 1 ≤ K → Initial c N η → dist x c < 3 * η →
      2 * ‖w‖ < η → j ≤ m + N → critical j x ≠ 0) ∧
    (∀ {x w c : ℂ} {m q b N : ℕ} {K L η : ℝ},
      Rapid x w m q b K → Initial c N η → dist x c < 3 * η →
      1 ≤ L → L ≤ K → (256 * L + 2) * ‖w‖ < η → m ≤ q → q ≤ m + N →
      (∀ i, m ≤ i → i ≤ m + N → ∀ y, (quad x)^[i] y = 0 → y ≠ quad x w →
        dist x (quad x w) ≤ L * dist x y) → m + N + 1 < b) :=
  ⟨fun hs hk hh hd hm hl ↦ hs.excludes hk hh hd hm hl,
   fun hs hk hh hm hd hv hl ho ↦ hs.no_hit hk hh hm hd hv hl ho,
   fun hs hk hh hd hu hl ↦ hs.excludes hk hh hd hu hl,
   fun hs hh hd hk hv ht hu hp ho ↦ hs.order hh hd hk hv ht hu hp ho⟩

/-- **Unified `Peers` root-comparison constant (`other_roots` + `compact_roots`) and fixed-point uniqueness (`at_most_one`):** -/
public theorem ramified_peers_root_comparison_and_uniqueness :
    ∃ K : ℝ, 1 ≤ K ∧
      (∀ {a x : ℂ} {q i : ℕ} {R r : ℝ} {f g},
        0 < R → R ≤ 1 → 0 < r → 3 * r ≤ R / 2 → 4 * r ≤ Marked.windowRadius (R / 2) →
        dist x a = r → Pull a R q f → f a = a →
        (∀ z ∈ ball x (r / 8), critical q z ≠ 0) →
        (∀ z ∈ ball x (r / 8), critical i z ≠ 0) → Pull a R i g →
        (∀ y ∈ ball a R, f y ≠ g y) → dist x (f x) ≤ K * dist x (g x)) ∧
      (∀ {a x : ℂ} {q : ℕ} {R r : ℝ} {f},
        0 < R → R ≤ 1 → 0 < r → 3 * r ≤ R / 2 → 4 * r ≤ Marked.windowRadius (R / 2) →
        dist x a = r → clear a R q → Pull a R q f → f a = a →
        (∀ z ∈ ball x (r / 8), critical q z ≠ 0) →
        ∀ y, (quad x)^[q] y = 0 → y ≠ f x → dist x (f x) ≤ K * dist x y) ∧
      (∀ {a x y z : ℂ} {q : ℕ} {R r : ℝ} {g},
        0 < R → R ≤ 1 → 3 * r ≤ R / 2 → 4 * r ≤ Marked.windowRadius (R / 2) →
        dist x a = r → Pull a R q g → y ∈ ball x (2 * r) → z ∈ ball x (2 * r) →
        g y = y → g z = z → y = z) := by
  obtain ⟨K₁, hK₁, hoth⟩ := Ramified.other_roots
  obtain ⟨K₂, hK₂, hcmp⟩ := Ramified.compact_roots
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro a x q i R r f g hR hR1 hr h3r h4r hxa hf hfa hq hi hg hne
    exact (hoth hR hR1 hr h3r h4r hxa hf hfa hq hi hg hne).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro a x q R r f hR hR1 hr h3r h4r hxa hcl hf hfa hq y hy hne
    exact (hcmp hR hR1 hr h3r h4r hxa hcl hf hfa hq y hy hne).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro a x y z q R r g hR hR1 h3r h4r hxa hg hy hz hgy hgz
    exact Ramified.at_most_one hR hR1 h3r h4r hxa hg hy hz hgy hgz

/-- **At most 2 hits for the ratio of disjoint pullbacks on `ball x (2 * r)` (`RamifiedPeers.scarce`):** -/
public theorem ramified_peers_scarce_two_hits
    {a x : ℂ} {q i : ℕ} {R r : ℝ} {f g : ℂ → ℂ}
    (hR : 0 < R) (hR1 : R ≤ 1) (h3r : 3 * r ≤ R / 2) (h4r : 4 * r ≤ Marked.windowRadius (R / 2))
    (hxa : dist x a = r) (hf : Pull a R q f) (hg : Pull a R i g)
    (hne : ∀ z ∈ ball a R, f z ≠ g z) :
    FewHits (fun z ↦ (g z - z) / (g z - f z)) x (2 * r) 2 :=
  Ramified.scarce hR hR1 h3r h4r hxa hf hg hne

/-- **Holomorphic pullback extension near `Initial c N η`, `8`-Lipschitz variation, and `lift_from` (`RamifiedSurplus`):** -/
public theorem ramified_surplus_initial_extend_and_variation :
    (∀ {c a x y : ℂ} {N q j : ℕ} {η r R : ℝ},
      Initial c N η → j ≤ N → dist a c < η → ‖a‖ ≤ 2 → 0 < r → r ≤ η →
      R ≤ 1 → 16 * r ≤ η * R → clear a R q → x ∈ ball a r → dist y x < η →
      (quad x)^[q + j] y = 0 → ∃ g, Pull a r (q + j) g ∧ g x = y) ∧
    (∀ {a x : ℂ} {q : ℕ} {R : ℝ} {f : ℂ → ℂ},
      0 < R → R ≤ 1 → ‖a‖ ≤ 2 → Pull a R q f → x ∈ ball a R →
      R * dist (f x) (f a) ≤ 8 * dist x a) ∧
    (∀ {a x z : ℂ} {q j : ℕ} {r : ℝ} {f : ℂ → ℂ},
      x ∈ ball a r → Pull a r q f → (∀ t ∈ ball a r, ∀ i < j, critical i t ≠ f t) →
      (quad x)^[j] z = f x → ∃ g, Pull a r (q + j) g ∧ g x = z) :=
  ⟨fun hs hl hd hv hp ht hb hu hw hk ho he ↦ hs.extend hl hd hv hp ht hb hu hw hk ho he,
   fun hp hl hv hs hh ↦ Ramified.variation hp hl hv hs hh,
   fun hs hh hv hk ↦ Ramified.lift_from hs hh hv hk⟩

end
end MandelbrotArea.Periods.QuadTransferRamifiedLatePeersSurplusBridge
