module

public import MandelbrotArea.ComponentPeriods
public import MandelbrotArea.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Connecting the gap question to the Lambert endpoint

No coverage conjecture is assumed for the unconditional equivalences.
The last theorems isolate sufficient hypotheses on the component geometry.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- The closure of attracting parameters already contains the entire
boundary. Only density on the interior has to be added. -/
public theorem gap_zero_geometry :
    Tendsto gridGap atTop (𝓝 0) ↔
      (volume {c | c ∈ frontier M ∧ c ∈ closure centers ∧ Degenerates c} = 0 ∧
        closure attracting = M) := by
  rw [gap_zero_iff, exceptional_null_iff, boundary_obstruction]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro dense
    have closed : IsClosed M := M_eq_multibrot ▸ isCompact_multibrot.isClosed
    apply Subset.antisymm (closed.closure_subset_iff.mpr all_subset)
    intro c hc
    by_cases h : c ∈ interior M
    · exact dense h
    · exact boundary_approximated ⟨subset_closure hc,h⟩
  · intro h
    exact interior_subset.trans (show M ⊆ closure attracting by rw [h])

public theorem finite_slope_iff :
    (∃ d : ℝ, Tendsto quotient (𝓝[<] 1) (𝓝 d)) ↔
      Summable (fun q ↦ area q * q) := by
  constructor
  · rintro ⟨d,h⟩
    by_contra ns
    exact not_tendsto_atTop_of_tendsto_nhds h (infinite_slope ns)
  · exact fun sm ↦ ⟨_,finite_slope sm⟩

namespace Neighborhoods

variable (W : Neighborhoods)

/-- The coverage can deteriorate in proportion to a specified function
of the period and also linearly in the number of steps. -/
@[expose] public def WeightedCover (f : ℕ → ℝ) (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (K : ℝ), Function.Injective U ∧ 0 < K ∧
    (∀ n, c ∈ W.region (U n)) ∧ ∀ᶠ n in atTop,
      volume.real (W.region (U n)) ≤ K * ((n:ℝ)+1) * f (period (U n)) * volume.real (U n).val

public theorem weighted_cover_null {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q)
    (sm : Summable (fun q ↦ area q * f q)) : volume {c | W.WeightedCover f c} = 0 := by
  have h : ∀ᵐ c : ℂ ∂volume, ¬ W.WeightedCover f c := by
    filter_upwards [W.weighted_ae hf sm] with c s
    rintro ⟨U,K,inj,hK,hit,le⟩
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_norm_bounded_eventually_nat ((s U inj hit).mul_left K) ?_
    filter_upwards [le] with n hn
    have p : 0 < volume.real (W.region (U n)) :=
      ENNReal.toReal_pos (W.pos _) (W.finite _)
    rw [Nat.cast_add,Nat.cast_one,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/(n+1)),
      ← mul_div_assoc, ← mul_div_assoc,div_le_div_iff₀ (by positivity) p]
    linarith
  simpa [ae_iff] using h

/-- The premise concerns only the parameters that have survived all
the previous null-set arguments. -/
public theorem weighted_gap_zero {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q)
    (sm : Summable (fun q ↦ area q * f q))
    (cover : ∀ᵐ c : ℂ ∂volume, c ∈ W.survivors → W.WeightedCover f c) :
    Tendsto gridGap atTop (𝓝 0) := by
  rw [gap_zero_iff,W.survivor_area]
  have bad : ∀ᵐ c : ℂ ∂volume, ¬ W.WeightedCover f c := by
    simpa [ae_iff] using W.weighted_cover_null hf sm
  have h : ∀ᵐ c : ℂ ∂volume, c ∉ W.survivors := by
    filter_upwards [bad,cover] with c hn h hc using hn (h hc)
  simpa [ae_iff] using h

/-- If neighborhoods with period-dependent area losses cover almost
every survivor, a finite endpoint slope implies a vanishing gap. -/
public theorem gap_zero_of_slope_and_cover
    (slope : ∃ d : ℝ, Tendsto quotient (𝓝[<] 1) (𝓝 d))
    (cover : ∀ᵐ c : ℂ ∂volume, c ∈ W.survivors →
      W.WeightedCover (fun q ↦ q) c) :
    Tendsto gridGap atTop (𝓝 0) :=
  W.weighted_gap_zero (fun _ ↦ Nat.cast_nonneg _) (finite_slope_iff.mp slope) cover

end Neighborhoods
end
end MandelbrotArea.Periods
