module

public import MandelbrotArea.QuadTransferPersistentPairsSurgeryEightfoldBridge
public import MandelbrotArea.SurgeryFringeCoverage
public import MandelbrotArea.SurgeryHorizonCoverage
public import MandelbrotArea.SurgeryOneBranchCoverage
public import MandelbrotArea.SurgeryParabolaCoverage
public import MandelbrotArea.SurgeryPrefixCoverage
public import MandelbrotArea.SurgeryPrefixPackingCoverage
public import MandelbrotArea.SurgeryPressureCoverage
public import MandelbrotArea.SurgeryRayProductCoverage
public import MandelbrotArea.SurgeryShellCoverage
public import MandelbrotArea.SurgeryShiftBridgeCoverage
public import MandelbrotArea.SurgerySingleDeepCoverage
public import MandelbrotArea.SurgerySingleDeepPairCoverage

/-!
# Pass 110: Twelvefold `Surgery*Coverage` Completion (26/26 Prebuilt Surgery Coverage Modules)

Completes the full 26-module `Surgery*Coverage` family (6 in Pass 106 + 8 in Pass 109 + 12 here)
by bridging `SurgeryFringeCoverage`, `SurgeryHorizonCoverage`, `SurgeryOneBranchCoverage`,
`SurgeryParabolaCoverage`, `SurgeryPrefixCoverage`, `SurgeryPrefixPackingCoverage`,
`SurgeryPressureCoverage`, `SurgeryRayProductCoverage`, `SurgeryShellCoverage`,
`SurgeryShiftBridgeCoverage`, `SurgerySingleDeepCoverage`, and `SurgerySingleDeepPairCoverage`
onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `surgery_fringe_horizon_parabola_prefix_prefixPacking_null`: zero-area elimination inside
   `InfiniteReturns \ attracting` of `Fringe`, `Horizon`, `Parabola`, `Prefix`, and
   `PrefixPacking` coverage loci.
2. `surgery_pressure_rayProduct_shell_shiftBridge_null`: zero-area elimination inside
   `ℂ \ attracting` of `Pressure.{coverage, disk_coverage}`, `RayProduct.coverage`,
   `Shell.coverage`, and `ShiftBridge.coverage`.
3. `surgery_oneBranch_singleDeep_pair_null`: zero-area elimination inside `exceptional` of
   `OneBranch.coverage`, `SingleDeep.coverage`, and `SingleDeep.pair_coverage`.
4. `coreExceptional_surgery_fringe_horizon_parabola_prefix_prefixPacking_obstructions`:
   simultaneous pointwise `Fringe.obstruction`, `Horizon.obstruction`, `Parabola.obstruction`,
   `Prefix.{obstruction, many}`, and `PrefixPacking.obstruction` on
   `coreExceptional ∩ InfiniteReturns \ attracting`.
5. `coreExceptional_surgery_pressure_rayProduct_shell_shiftBridge_obstructions`:
   simultaneous pointwise `Pressure.obstruction`, `RayProduct.{obstruction, many, growing}`,
   `Shell.obstruction`, and `ShiftBridge.close` on `coreExceptional \ attracting`.
6. `coreExceptional_surgery_oneBranch_singleDeep_pair_obstructions`: simultaneous pointwise
   `OneBranch.obstruction`, `SingleDeep.obstruction`, and the derived `SingleDeep.pair_coverage`
   obstruction on `coreExceptional`, plus universal `Horizon.alternative` on
   `coreExceptional ∩ InfiniteReturns`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferSurgeryTwelvefoldCompletionBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Schottky

/-- **Zero-area elimination inside `InfiniteReturns \ attracting` of `Fringe`, `Horizon`, `Parabola`, `Prefix`, and `PrefixPacking` coverage loci:** -/
public theorem surgery_fringe_horizon_parabola_prefix_prefixPacking_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∉ attracting ∧
      ((∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
          Fringe.Local c C A n H ∧ Fringe.Accessible c C A n H) ∨
       (∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
          Horizon.Profile c C A n H) ∨
       (∃ B : ℝ, 0 < B ∧ ∃ᶠ n in atTop, ∃ H : ↑components, Cluster.Nearest c n H ∧
          dist c (central H).val * jac H ≤ B * Crowd.times n H) ∨
       (∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ ∃ᶠ n in atTop, Low c C n ∧
          ∃ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H ∧ 10 ^ 34 ≤ Crowd.times n H ∧
            0 < R ∧ 1 ≤ T ∧ R ≤ 2 * dist c (central H).val ∧
            R ≤ T * (R - dist c (central H).val) ∧
            T ^ 3 * Prefix.burden c n C R ≤ B * (Crowd.times n H) ^ 2) ∨
       (∃ δ B A : ℝ, 0 < δ ∧ 1 ≤ B ∧ 1 ≤ A ∧ ∃ᶠ m in atTop, δ ≤ Contacts.gain c m ∧
          ∃ i j, i + 1 + j = m ∧ PrefixPacking.Protected c i j B ∧
            ∀ l ≤ j, ‖dyn c m‖ ≤ A * ‖dyn c (i + 1)‖ * ‖dyn c l‖))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hinf, hna, hdisj⟩
  rcases hdisj with ⟨C, A, hC, hA, hfr⟩ | ⟨C, A, hC, hA, hhor⟩ | ⟨B, hB, hpar⟩ | ⟨C, B, hC, hB, hpre⟩ | ⟨δ, B, A, hδ, hB, hA, hpp⟩
  · exact Fringe.coverage hinf hC hA hfr
  · exact Horizon.coverage hna hC hA hhor
  · exact Parabola.coverage hna hB hpar
  · exact Prefix.coverage hna hC hB hpre
  · exact PrefixPacking.coverage hna hδ hB hA hpp

/-- **Zero-area elimination inside `ℂ \ attracting` of `Pressure`, `RayProduct`, `Shell`, and `ShiftBridge` coverage loci:** -/
public theorem surgery_pressure_rayProduct_shell_shiftBridge_null :
    volume {c : ℂ | c ∉ attracting ∧
      ((∃ B : ℝ, 1 ≤ B ∧ ∃ᶠ n in atTop, ∃ (H : ↑components) (R T t : ℝ),
          TwoScale.Path c n H R T ∧ RayProduct.offset H ≤ t ∧ t ≤ Parabola.reach n H ∧
          2 * t ≤ dist c (central H).val ∧
          T ^ 3 * Prefix.burden c n 1 R * t ≤
            B * Parabola.reach n H * (Pressure.strength c n H R t + Crowd.times n H)) ∨
       (∃ B : ℝ, 1 ≤ B ∧ ∃ᶠ n in atTop, ∃ (H : ↑components) (R T t : ℝ),
          TwoScale.Path c n H R T ∧ RayProduct.offset H ≤ t ∧ t ≤ Parabola.reach n H ∧
          2 * t ≤ dist c (central H).val ∧ t + dist c (central H).val ≤ R ∧
          T ^ 3 * Prefix.burden c n 1 R * t ≤
            B * Parabola.reach n H * Strip.weight (central H).val (Prefix.complete n H) t) ∨
       (∃ B : ℝ, 1 ≤ B ∧ ∃ᶠ n in atTop, ∃ (H : ↑components) (L : ℝ),
          Cluster.Nearest c n H ∧ 10 ^ 34 ≤ Crowd.times n H ∧ 1 ≤ L ∧
          Real.log (Crowd.times n H) ≤ L ∧ RayProduct.base (4 * period H) ≤ L * Crowd.times n H ∧
          RayProduct.loadAt c H n L ≤ B * (Crowd.times n H) ^ 2) ∨
       (∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
          Cluster.Nearest c n H ∧ Shell.reduced c n C (dist c (central H).val) ≤ B * (Crowd.times n H) ^ 2) ∨
       (∃ δ B T A : ℝ, 0 < δ ∧ 1 ≤ B ∧ 1 ≤ T ∧ ∃ᶠ n in atTop,
          ∃ (a : ℂ) (R : ℝ) (i j : ℕ) (W : ℂ → ℂ),
            ShiftBridge.ReturnAt c a R δ B i j n W ∧ ShiftBridge.Flat c i j A ∧
            ShiftBridge.Moving c W i T))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hna, hdisj⟩
  rcases hdisj with ⟨B, hB, hpr⟩ | ⟨B, hB, hdk⟩ | ⟨B, hB, hrp⟩ | ⟨C, B, hC, hB, hsh⟩ | ⟨δ, B, T, A, hδ, hB, hT, hsb⟩
  · exact Pressure.coverage hna hB hpr
  · exact Pressure.disk_coverage hna hB hdk
  · exact RayProduct.coverage hna hB hrp
  · exact Shell.coverage hna hC hB hsh
  · exact ShiftBridge.coverage hna hδ hB hT A hsb

/-- **Zero-area elimination inside `exceptional` of `OneBranch`, `SingleDeep`, and `SingleDeep.pair_coverage` loci:** -/
public theorem surgery_oneBranch_singleDeep_pair_null :
    volume {c : ℂ | c ∈ exceptional ∧
      ((∃ (A δ B K : ℝ) (q : ℕ), 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ B ∧ 1 ≤ K ∧
          ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧ Low c A (p + m) ∧
            OneBranch.Phase c H m δ ∧ FiniteSheet.Shield c H m B ∧ OneBranch.Pick c H m δ K q) ∨
       (∃ (δ A B K : ℝ) (q : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < A ∧ 1 ≤ B ∧ 1 ≤ K ∧
          ∃ᶠ i in atTop, ∃ (H : ↑components) (m : ℕ), period H = i ∧ Low c A (i + m) ∧
            OneBranch.Stage c H m δ ∧ OneBranch.Comparable c H m δ K q ∧
            FiniteSheet.Shield c H (m / 2) B) ∨
       (∃ (A δ : ℝ) (q : ℕ), 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧ Low c A (p + m) ∧
            OneBranch.Stage c H m δ ∧ SingleDeep.Pair c H m δ ∧
            ∀ i < m, ∀ g, Pull c ((1 + δ) * dist c (central H).val) i g →
              FiniteSheet.Sites c ((1 + δ) * dist c (central H).val) p q g))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hexc, hdisj⟩
  rcases hdisj with ⟨A, δ, B, K, q, hA, hδ0, hδ1, hB, hK, hob⟩ | ⟨δ, A, B, K, q, hδ0, hδ1, hA, hB, hK, hsd⟩ | ⟨A, δ, q, hA, hδ0, hδ1, hpr⟩
  · exact OneBranch.coverage hexc hA hδ0 hδ1 hB hK q hob
  · exact SingleDeep.coverage hexc hδ0 hδ1 hA hB hK q hsd
  · exact SingleDeep.pair_coverage hexc hA hδ0 hδ1 q hpr

/-- **Simultaneous pointwise `Fringe`, `Horizon`, `Parabola`, `Prefix`, and `PrefixPacking` obstructions on `coreExceptional ∩ InfiniteReturns \ attracting`:** -/
public theorem coreExceptional_surgery_fringe_horizon_parabola_prefix_prefixPacking_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hinf : Renorm.InfiniteReturns c) (hna : c ∉ attracting) :
    (∀ {C A ε : ℝ}, 1 ≤ C → 1 ≤ A → ∀ K : ℝ, 0 < ε →
      ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Fringe.Local c C A n H →
        Approach.radius c C n H < ε ∧
        ∃ G : ↑components, ∃ z : ℂ, Fringe.Mark c n (dist c (central H).val)
          (Crowd.width C n H) (A * Crowd.times n H) G z ∧
          Real.exp K * (Crowd.width C n H * (10 ^ 7 * A) * period G) < 2 * (period H : ℝ)) ∧
    (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A → ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components,
      Cluster.Nearest c n H →
        A * Crowd.times n H < Crowd.total c n (dist c (central H).val)
          (Circuit.near c n (2 * Horizon.radius c C n H)) ∨
        ∃ V : ↑components, dist c (central V).val ≤ 200000001 * Horizon.radius c C n H ∧
          A * (period V : ℝ) < period H) ∧
    (∀ {B : ℝ}, 0 < B → ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      B * Crowd.times n H < dist c (central H).val * jac H) ∧
    (∀ {C B : ℝ}, 1 ≤ C → 0 < B → ∀ᶠ n in atTop, Low c C n → ∀ (H : ↑components) (R T : ℝ),
      Cluster.Nearest c n H → 10 ^ 34 ≤ Crowd.times n H → 0 < R → 1 ≤ T →
      R ≤ 2 * dist c (central H).val → R ≤ T * (R - dist c (central H).val) →
      B * (Crowd.times n H) ^ 2 < T ^ 3 * Prefix.burden c n C R) ∧
    (∀ {δ B A : ℝ}, 0 < δ → 1 ≤ B → 1 ≤ A → ∀ᶠ m in atTop, δ ≤ Contacts.gain c m →
      ∀ i j, i + 1 + j = m → PrefixPacking.Protected c i j B →
        ∃ l ≤ j, A * ‖dyn c (i + 1)‖ * ‖dyn c l‖ < ‖dyn c m‖) :=
  ⟨fun hC hA K hε => Fringe.obstruction hinf hC hA hc.2.2.2.2.2.2 K hε,
   fun hC hA => Horizon.obstruction hna hC hA hc.2.2.2.2.2.2,
   fun hB => Parabola.obstruction hna hB hc.2.2.2.2.2.2,
   fun hC hB => Prefix.obstruction hna hC hc.2.2.2.2.2.2 hB,
   fun hδ hB hA => PrefixPacking.obstruction hna hc.2.2.2.2.2.2 hδ hB hA⟩

/-- **Simultaneous pointwise `Pressure`, `RayProduct`, `Shell`, and `ShiftBridge` obstructions on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_surgery_pressure_rayProduct_shell_shiftBridge_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {B : ℝ}, 1 ≤ B → ∀ᶠ n in atTop, ∀ (H : ↑components) (R T t : ℝ),
      TwoScale.Path c n H R T → RayProduct.offset H ≤ t → t ≤ Parabola.reach n H →
      2 * t ≤ dist c (central H).val →
      B * Parabola.reach n H * (Pressure.strength c n H R t + Crowd.times n H) <
        T ^ 3 * Prefix.burden c n 1 R * t) ∧
    (∀ {B : ℝ}, 1 ≤ B →
      (∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10 ^ 34 ≤ Crowd.times n H →
        B * (Crowd.times n H) ^ 2 < ∑ G ∈ RayProduct.neighborhood c H (RayProduct.width n H), Crowd.times n G) ∧
      (∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10 ^ 34 ≤ Crowd.times n H →
        B * Crowd.times n H < RayProduct.weight c H (RayProduct.width n H))) ∧
    (∀ {C B : ℝ}, 1 ≤ C → 0 < B → ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components,
      Cluster.Nearest c n H → B * (Crowd.times n H) ^ 2 < Shell.reduced c n C (dist c (central H).val)) ∧
    (∀ {δ B T : ℝ}, 0 < δ → 1 ≤ B → 1 ≤ T → ∀ A : ℝ, ∀ᶠ n in atTop,
      ∀ {a : ℂ} {R : ℝ} {i j : ℕ} {W : ℂ → ℂ},
        ShiftBridge.ReturnAt c a R δ B i j n W → ShiftBridge.Flat c i j A →
        T * dist (ShiftBridge.follow W c) (critical (i + 1) c) < ‖critical i c‖ ^ 2) :=
  ⟨fun hB => Pressure.obstruction hna hB hc.2.2.2.2.2.2,
   fun hB => ⟨RayProduct.many hna hB hc.2.2.2.2.2.2, RayProduct.growing hna hB hc.2.2.2.2.2.2⟩,
   fun hC hB => Shell.obstruction hna hC hc.2.2.2.2.2.2 hB,
   fun hδ hB hT A => ShiftBridge.close hna hc.2.2.2.2.2.2 hδ hB hT A⟩

/-- **Simultaneous pointwise `OneBranch`, `SingleDeep`, and `SingleDeep.pair_coverage` obstructions on `coreExceptional`, plus universal `Horizon.alternative`:** -/
public theorem coreExceptional_surgery_oneBranch_singleDeep_pair_obstructions :
    (∀ {c : ℂ}, c ∈ coreExceptional →
      (∀ {A δ B K : ℝ}, 1 ≤ A → 0 < δ → δ ≤ 1 → 1 ≤ B → 1 ≤ K → ∀ q : ℕ,
        ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → Low c A (p + m) →
          OneBranch.Phase c H m δ → FiniteSheet.Shield c H m B → ¬ OneBranch.Pick c H m δ K q) ∧
      (∀ {δ A B K : ℝ}, 0 < δ → δ ≤ 1 → 1 ≤ A → 1 ≤ B → 1 ≤ K → ∀ q : ℕ,
        ∀ᶠ i in atTop, ∀ (H : ↑components) (m : ℕ), period H = i → Low c A (i + m) →
          OneBranch.Stage c H m δ → FiniteSheet.Shield c H (m / 2) B →
          ¬ OneBranch.Comparable c H m δ K q) ∧
      (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ → δ ≤ 1 → ∀ q : ℕ,
        ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → Low c A (p + m) →
          OneBranch.Stage c H m δ → SingleDeep.Pair c H m δ →
          ∃ i < m, ∃ g, Pull c ((1 + δ) * dist c (central H).val) i g ∧
            ¬ FiniteSheet.Sites c ((1 + δ) * dist c (central H).val) p q g)) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
        A * Crowd.times n H < Crowd.total c n (dist c (central H).val)
          (Circuit.near c n (2 * Horizon.radius c C n H)) ∨
        ∃ V : ↑components, dist c (central V).val ≤ 200000001 * Horizon.radius c C n H ∧
          A * (period V : ℝ) < period H) := by
  constructor
  · intro c hc
    refine ⟨fun hA hδ0 hδ1 hB hK q => OneBranch.obstruction hc.1 hc.2.2.2.2.2.2 hA hδ0 hδ1 hB hK q,
      fun hδ0 hδ1 hA hB hK q => SingleDeep.obstruction hc.1 hc.2.2.2.2.2.2 hδ0 hδ1 hA hB hK q,
      fun {A δ} hA hδ0 hδ1 q => ?_⟩
    have hnot : ¬ (∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
        Low c A (p + m) ∧ OneBranch.Stage c H m δ ∧ SingleDeep.Pair c H m δ ∧
        ∀ i < m, ∀ g, Pull c ((1 + δ) * dist c (central H).val) i g →
          FiniteSheet.Sites c ((1 + δ) * dist c (central H).val) p q g) :=
      fun h => hc.2.2.2.2.2.2 (SingleDeep.pair_coverage hc.1 hA hδ0 hδ1 q h)
    filter_upwards [not_frequently.mp hnot] with p hp H m hper hlow hst hpair
    by_contra hall
    push Not at hall
    exact hp ⟨H, m, hper, hlow, hst, hpair, hall⟩
  · obtain ⟨C, hC, halt⟩ := Horizon.alternative
    refine ⟨C, hC, fun hc hinf => ?_⟩
    obtain ⟨hfreq, hdisj⟩ := halt _ hinf
    exact ⟨hfreq, hdisj.resolve_left hc.2.2.2.2.2.2⟩

end
end MandelbrotArea.Periods.QuadTransferSurgeryTwelvefoldCompletionBridge
