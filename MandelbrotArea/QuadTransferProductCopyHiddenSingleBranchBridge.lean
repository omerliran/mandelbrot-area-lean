module

public import MandelbrotArea.QuadTransferRealCoverageSurgeryBlocksBridge
public import MandelbrotArea.SurgeryProductCopyAlternative
public import MandelbrotArea.SurgeryProductCopyLinear
public import MandelbrotArea.RimReturnHidden
public import MandelbrotArea.SingleBranchPerturbNull

/-!
# Pass 80: ProductCopy Alternatives, RimReturnHidden Inverses, Thurston-Levin-Lyubich Identities, and Single-Branch Perturbation Nullity

Bridges prebuilt `SurgeryProductCopyAlternative`, `SurgeryProductCopyLinear`,
`RimReturnHidden`, and `SingleBranchPerturbNull` directly into `Renorm.InfiniteReturns`
and `coreExceptional`:

1. `coreExceptional_productCopy_forced_alternative`: every `c ∈ coreExceptional`
   must eventually satisfy the `Surgery.ProductCopy.alternative` dichotomy along
   all bounded-derivative high-gain return times `‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ gain c n`.
2. `infiniteReturns_productCopy_alternative_obstruction_null`: zero-area elimination
   inside `InfiniteReturns` of all parameters that frequently violate the
   `Surgery.ProductCopy.alternative` dichotomy (`volume = 0`).
3. `infiniteReturns_missing_landings_hidden_inverse`: unconditional bridge from
   `RimReturnHidden.Missing.hidden` giving analytic `c`-omitting inverse branches
   `Hidden c i x (r * L)` on `ball 0 (r * L)` for every `InfiniteReturns`
   parameter with `Missing c`.
4. `productCopy_linear_distortion_on_entire_univalent_disk`: quantitative derivative
   and affine-approximation distortion bounds on entire functions univalent on
   `ball c (128 * B * r)`.
5. `infiniteReturns_thurston_levin_lyubich_identity`: exact unconditional
   Thurston-Levin-Lyubich identity `deriv (critical q) c / dyn c q = 1 + ∑ k ∈ Icc 1 q, (dyn c k)⁻¹`
   at every `q : ℕ` for every `InfiniteReturns c` parameter.
6. `infiniteReturns_single_branch_and_param_deriv_null_combined`: unified zero-area
   elimination inside `InfiniteReturns` combining both single-branch perturbation
   and parameter-derivative comparability loci.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferProductCopyHiddenSingleBranchBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits.Rescaling
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery.ProductCopy
open MandelbrotArea.Periods.Surgery.ResidualProduct
open MandelbrotArea.Periods.Ramified.Landing.FullPull

/-- Forced `Surgery.ProductCopy.alternative` dichotomy on every `c ∈ coreExceptional`:
with a universal constant `C ≥ 1` independent of `c`, eventually every return time `n`
with `‖dyn c (n + 1)‖ ≤ D` and `δ ≤ Contacts.gain c n` exhibits a `Short` pair `(i, j)`
satisfying either `q * (j + 1) ≤ n + 1` or an expanding `Replica + Small` block. -/
public theorem coreExceptional_productCopy_forced_alternative
    {B A δ D T H : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : Span.scaleCost ≤ A) (hH : 2 ≤ H)
    (hT : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ coreExceptional →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j : ℕ, 2 * (i + j) + 1 < n ∧ Short c n i j A H C ∧
          (q * (j + 1) ≤ n + 1 ∨
            (i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
              Replica c i j B ∧ Small c n i j A)) := by
  obtain ⟨C, hC, hall⟩ := Surgery.ProductCopy.alternative hδ hA hH hT hB hD q hq
  exact ⟨C, hC, fun hc ↦ hall hc.1 hc.2.2.2.2.2.2⟩

/-- Zero-area elimination inside `Renorm.InfiniteReturns` of parameters frequently
violating the `Surgery.ProductCopy.alternative` dichotomy along bounded-derivative
high-gain return times. -/
public theorem infiniteReturns_productCopy_alternative_obstruction_null
    {B A δ D T H : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : Span.scaleCost ≤ A) (hH : 2 ≤ H)
    (hT : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
          ∀ i j : ℕ, 2 * (i + j) + 1 < n → Short c n i j A H C →
            ¬ (q * (j + 1) ≤ n + 1 ∨
              (i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
                Replica c i j B ∧ Small c n i j A))} = 0 := by
  obtain ⟨C, hC, hall⟩ := Surgery.ProductCopy.alternative hδ hA hH hT hB hD q hq
  refine ⟨C, hC, measure_mono_null ?_ ample_null⟩
  rintro c ⟨hinf, hfreq⟩
  refine ⟨hinf.exceptional_mem.1, ?_⟩
  by_contra hnot
  obtain ⟨n, ⟨hd, hg, hno⟩, hok⟩ := (hfreq.and_eventually (hall hinf.exceptional_mem hnot)).exists
  obtain ⟨i, j, hij, hshort, halt⟩ := hok hd hg
  exact hno i j hij hshort halt

/-- Unconditional `RimReturnHidden.Missing.hidden` bridge on `Renorm.InfiniteReturns`:
without bounded comparable landings (`Missing c`), every sufficiently small precritical
point `x` separated from `c` at scale `κ * L^2` admits an analytic `c`-omitting inverse
branch on `ball 0 (r * L)`. -/
public theorem infiniteReturns_missing_landings_hidden_inverse {c : ℂ} {κ r : ℝ}
    (hmiss : Missing c) (hinf : Renorm.InfiniteReturns c)
    (hκ : 0 < κ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L : ℝ} {i : ℕ} {x : ℂ},
      0 < L → L < δ → (quad c)^[i] x = 0 →
      (∀ j < i, L ≤ ‖(quad c)^[j] x‖) → κ * L ^ 2 ≤ dist x c →
      Hidden c i x (r * L) :=
  hmiss.hidden hinf hκ hr0 hr1

/-- Quantitative derivative and affine-approximation distortion bounds on entire
functions univalent on `ball c (128 * B * r)`. -/
public theorem productCopy_linear_distortion_on_entire_univalent_disk
    {c z : ℂ} {B r : ℝ} {f : ℂ → ℂ}
    (hB : 1 ≤ B) (hr : 0 < r) (hdist : dist z c = r)
    (hana : AnalyticOnNhd ℂ f univ) (hinj : InjOn f (ball c (128 * B * r))) :
    B * dist (deriv f z) (deriv f c) ≤ ‖deriv f c‖ ∧
    B * ‖f z - f c - deriv f c * (z - c)‖ ≤ r * ‖deriv f c‖ :=
  Surgery.ProductCopy.linear hB hr hdist hana hinj

/-- Exact unconditional Thurston-Levin-Lyubich identity at every iterate `q : ℕ`
for every `Renorm.InfiniteReturns c` parameter. -/
public theorem infiniteReturns_thurston_levin_lyubich_identity {c : ℂ}
    (hc : Renorm.InfiniteReturns c) (q : ℕ) :
    deriv (critical q) c / dyn c q = 1 + ∑ k ∈ Finset.Icc 1 q, (dyn c k)⁻¹ :=
  deriv_critical_div_dyn_eq_one_add_sum c q (fun k _ ↦ hc.nonzero k)

/-- Unified zero-area elimination inside `Renorm.InfiniteReturns` combining both
the single-branch perturbation locus and the parameter-derivative comparability locus. -/
public theorem infiniteReturns_single_branch_and_param_deriv_null_combined :
    volume ({c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ C₀ α K : ℝ, 1 ≤ C₀ ∧ 0 ≤ α ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧ 1 / 48 ≤ Δ * ‖dyn c q‖ ∧ K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧ g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
          (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
            ‖(quad w)^[q] (g y) - y‖ ≤ α * Δ) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))} ∪
      {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ C₀ C_p K : ℝ, 1 ≤ C₀ ∧ 1 ≤ C_p ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let α : ℝ := C_p * K
          let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧ 1 / 48 ≤ Δ * ‖dyn c q‖ ∧ K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧ g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
          (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
            ‖deriv (fun t : ℂ ↦ (quad t)^[q] (g y)) w‖ ≤ C_p * ‖deriv (critical q) c‖) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))}) = 0 :=
  measure_union_null infiniteReturns_single_inverse_branch_perturb_null
    infiniteReturns_single_inverse_branch_param_deriv_null

end
end MandelbrotArea.Periods.QuadTransferProductCopyHiddenSingleBranchBridge
