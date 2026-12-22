module

public import MandelbrotArea.QuadTransferVisitRecordsDistortionClusterBridge
public import MandelbrotArea.UnivalentReturns
public import MandelbrotArea.UnivalentStep
public import MandelbrotArea.WeakPower
public import MandelbrotArea.WindowCenters
public import MandelbrotArea.WindowConstants
public import MandelbrotArea.Windows
public import MandelbrotArea.YoccozPuzzle

/-!
# Pass 102: Good-Window Box Elimination, Univalent Return Lifts, Weak-Power Peeling, Window Constants, and Yoccoz Puzzle Nesting

Bridges prebuilt `UnivalentReturns`, `UnivalentStep`, `WeakPower`, `WindowCenters`,
`WindowConstants`, `Windows`, and `YoccozPuzzle` with Pass 99's transport-coverage
obstructions onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_infinitely_many_good_windows_null`: zero-area elimination inside
   `InfiniteReturns` of parameters lying in `W.box` for infinitely many `W.Good` windows of
   arbitrarily high period `W.q = n + 1` (combining `Window.Good.{period_eq, score_bound}`
   with `by_periods` at `L = 40`).
2. `coreExceptional_good_window_period_ceiling_and_area`: every `c ∈ coreExceptional` with
   `InfiniteReturns c` has a finite period ceiling `N` above which no `W.Good` window with
   `N ≤ W.q` contains `c ∈ W.box`, while every `W.Good` containing `c ∈ W.box` satisfies
   `score c g.component ≤ 40`, `dist c W.a ^ 2 * π ≤ 40 * volume.real g.component.val`, and
   `‖centerDerivative W.a (W.q - 1)‖ * ‖W.t‖ ≤ 21 / 10`.
3. `univalent_returns_and_step_lift_package`: packages `Envelope.{onto, inward}` and
   `Contraction.{lift_zero, lift_open, lift_step}`.
4. `rank_weak_power_peeling_and_subroot_package`: packages `Rank.{peeling, select, subroot}`.
5. `explicit_window_constants_bracket_and_cutoff_package`: packages `Explicit.{seq_strict,
   window, locate, rankAt_iff, cutoff_bounds}`.
6. `yoccoz_puzzle_equipotential_nesting_and_dynamics_package`: packages
   `Parapuzzle.{preimage_quad_iter_equipotentialDomain, yoccozPiece_subset_equipotential_pow,
   yoccozPiece_nested, yoccozPiece_laminar, countable_yoccozPieces, mapsTo_quad_iter_yoccozPiece}`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferGoodWindowBoxYoccozWeakPowerBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Julia
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open MandelbrotArea.Periods.Parapuzzle
open MandelbrotArea.Rank
open MandelbrotArea.Explicit

/-- **Zero-area elimination of parameters in infinitely many `Window.Good` boxes inside `InfiniteReturns`:**
Every `W.Good` window with `W.q = n + 1` and `c ∈ W.box` yields a hyperbolic component of
period `n + 1` with `Periods.score c g.component ≤ 40`; infinitely many such periods force
`Ample c` via `by_periods` and hence have Lebesgue measure zero. -/
public theorem infiniteReturns_infinitely_many_good_windows_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ∃ W : Window, W.Good ∧ W.q = n + 1 ∧ c ∈ W.box} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hfreq⟩
  refine ⟨hinf, by_periods (L := 40) (by norm_num) ?_⟩
  exact hfreq.mono fun n ⟨W, g, hq, hbox⟩ =>
    ⟨g.component, g.period_eq.trans hq, g.score_bound hbox⟩

/-- **Finite period ceiling for `Window.Good` boxes on `InfiniteReturns ∩ coreExceptional`:** -/
public theorem coreExceptional_good_window_period_ceiling_and_area
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∃ N : ℕ, ∀ W : Window, W.Good → N ≤ W.q → c ∉ W.box) ∧
    (∀ (W : Window) (g : W.Good), c ∈ W.box →
      period g.component = W.q ∧
      Periods.score c g.component ≤ 40 ∧
      dist c W.a ^ 2 * Real.pi ≤ 40 * volume.real g.component.val ∧
      ‖centerDerivative W.a (W.q - 1)‖ * ‖W.t‖ ≤ 21 / 10) := by
  have hna : ¬ Ample c := hc.2.2.2.2.2.2
  have hsuite :=
    (QuadTransferTransportCoverageAnchorBridge.coreExceptional_transport_obstruction_suite
      hinf hc).2.2.1 40 (by norm_num)
  rw [Filter.eventually_atTop] at hsuite
  obtain ⟨M, hM⟩ := hsuite
  refine ⟨⟨M + 1, fun W g hq hbox => ?_⟩,
    fun W g hbox => ⟨g.period_eq, g.score_bound hbox, g.area_bound hbox, g.multiplier_bound⟩⟩
  have hgt : 40 < Periods.score c g.component :=
    hM (W.q - 1) (by omega) g.component (by rw [g.period_eq]; omega)
  exact hgt.not_ge (g.score_bound hbox)

/-- **Univalent return surjectivity, inward attracting neighborhood, and pullback lifting:** -/
public theorem univalent_returns_and_step_lift_package :
    (∀ {f : ℂ → ℂ} {U : Set ℂ}, Continuous f → IsOpenMap f → IsOpen U →
      IsCompact (filled f U) → IsPreconnected (filled f U) →
      SurjOn f (filled f U) (filled f U)) ∧
    (∀ {f : ℂ → ℂ} {U W : Set ℂ}, Continuous f → IsOpen U → InjOn f U →
      AnalyticOnNhd ℂ f U → IsCompact (closure W) → closure W ⊆ f '' U →
      closure W ⊆ U → filled f U ⊆ W → IsOpen W →
      ∃ n : ℕ, 0 < n ∧ ∃ B, IsCompact B ∧ B ⊆ f '' U ∧ filled f U ⊆ interior B ∧
        MapsTo (invFunOn f U) B B ∧ MapsTo ((invFunOn f U)^[n]) B (interior B)) ∧
    (∀ {c y : ℂ} {n : ℕ} {r : ℝ} {g : ℂ → ℂ} {S : Set ℂ},
      Pullback c y n r g → c ∉ g '' disk → IsPreconnected S →
      MapsTo (quad c) S (g '' disk) →
      IsOpen (g '' disk) ∧ Contraction.Lift c y (n + 1) r S) :=
  ⟨fun ht ho hu hk hs => Envelope.onto ht ho hu hk hs,
   fun ht hs hi hl ha hc hv hx hp => Envelope.inward ht hs hi hl ha hc hv hx hp,
   fun hp he hk hm => ⟨Contraction.lift_open hp, Contraction.lift_step hp he hk hm⟩⟩

/-- **Weak-power peeling, subset selection, and sub-root (`θ < 1 / 2`) exponent extraction:** -/
public theorem rank_weak_power_peeling_and_subroot_package :
    (∀ {β θ κ : ℝ}, 0 < β → 1 < θ * β → 0 < κ →
      ∃ K : ℝ, 0 < K ∧ ∀ {I : Finset ℕ} {D : ℕ → ℝ},
        κ < ∑ i ∈ I, (D i)⁻¹ ^ β →
        ∃ J : Finset ℕ, J ⊆ I ∧ J.Nonempty ∧ ∀ i ∈ J, D i ≤ K * J.card ^ θ) ∧
    (∀ {β κ : ℝ}, 2 < β → 0 < κ →
      ∃ θ K : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < K ∧ ∀ {I : Finset ℕ} {D : ℕ → ℝ},
        κ < ∑ i ∈ I, (D i)⁻¹ ^ β →
        ∃ J : Finset ℕ, J ⊆ I ∧ J.Nonempty ∧ ∀ i ∈ J, D i ≤ K * J.card ^ θ) :=
  ⟨fun hβ hθβ hκ => Rank.select hβ hθβ hκ,
   fun hβ hκ => Rank.subroot hβ hκ⟩

/-- **Explicit window-constant sequence, unique bracketing, and logarithmic cutoff bounds:** -/
public theorem explicit_window_constants_bracket_and_cutoff_package :
    StrictMono Explicit.seq ∧
    (∀ {k r : ℕ}, 1 ≤ k → 1 ≤ r →
      ((Explicit.seq (2 * k) * Explicit.seq r * 1681 ≤
          128 * (Explicit.seq k ^ 2 * Explicit.seq (r + 1)) ∧
        Explicit.seq k ^ 2 * Explicit.seq (r + 1) ≤
          128 * (Explicit.seq (2 * k) * Explicit.seq r * 1681)) ↔ r = k ^ 2)) ∧
    (∀ u : ℕ, ∃! k, Explicit.Brackets u k) ∧
    (∀ u : ℕ, 1681 ≤ u →
      (1 / 1200) * (Real.log (u : ℝ)) ^ 2 < Real.log (Explicit.cutoff u : ℝ) ∧
      Real.log (Explicit.cutoff u : ℝ) < (u : ℝ) * Real.log u) :=
  ⟨Explicit.seq_strict, fun hk hr => Explicit.window hk hr,
   Explicit.locate, fun u hu => Explicit.cutoff_bounds u hu⟩

/-- **Yoccoz puzzle equipotential pullback, nesting, laminarity, countability, and iterate mapping:** -/
public theorem yoccoz_puzzle_equipotential_nesting_and_dynamics_package
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c)
    (hang : ∀ w ∈ angles, ‖w‖ = 1) (R : ℝ) :
    (∀ n : ℕ, (quad c)^[n] ⁻¹' equipotentialDomain c R = equipotentialDomain c (R / 2 ^ n)) ∧
    (∀ (n : ℕ) (z : ℂ), yoccozPiece c angles R n z ⊆ equipotentialDomain c (R / 2 ^ n)) ∧
    (∀ {m n : ℕ}, m ≤ n → ∀ z : ℂ, yoccozPiece c angles R n z ⊆ yoccozPiece c angles R m z) ∧
    (∀ (n : ℕ) (x y : ℂ),
      yoccozPiece c angles R n x = yoccozPiece c angles R n y ∨
      Disjoint (yoccozPiece c angles R n x) (yoccozPiece c angles R n y)) ∧
    (∀ n : ℕ, (yoccozPiece c angles R n '' yoccozCut c angles R n).Countable) ∧
    (∀ {n k : ℕ} {z : ℂ}, k ≤ n → z ∈ yoccozCut c angles R n →
      MapsTo ((quad c)^[k]) (yoccozPiece c angles R n z)
        (yoccozPiece c angles R (n - k) ((quad c)^[k] z))) :=
  ⟨fun n => preimage_quad_iter_equipotentialDomain c R n,
   fun n z => yoccozPiece_subset_equipotential_pow c angles R n z,
   fun hmn z => yoccozPiece_nested c angles R hmn z,
   fun n x y => yoccozPiece_laminar c angles R n x y,
   fun n => countable_yoccozPieces h hang R n,
   fun hk hz => mapsTo_quad_iter_yoccozPiece hk hz⟩

end
end MandelbrotArea.Periods.QuadTransferGoodWindowBoxYoccozWeakPowerBridge
