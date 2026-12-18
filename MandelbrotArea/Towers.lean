module

public import MandelbrotArea.ComponentMass
public import MandelbrotArea.Distortion
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# An area criterion for the unresolved grid cells

Distinct components suffice. No nesting or disjointness requirement
is imposed on the chosen neighborhoods. Even a linear loss of relative
area along the sequence of neighborhoods is allowed.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def gridGap (n : ℕ) : ℝ :=
  (36 - (Grid.outside n : ℝ)) - (Grid.inside n : ℝ)

public theorem gap_converges : Tendsto gridGap atTop (𝓝 (volume.real exceptional)) := by
  unfold gridGap
  simpa only [Grid.gap,Rat.cast_sub,Rat.cast_ofNat] using Grid.gap_limit

public theorem gap_zero_iff :
    Tendsto gridGap atTop (𝓝 0) ↔ volume exceptional = 0 := by
  have f := measure_ne_top_of_subset (show exceptional ⊆ M from sdiff_subset) Interior.finite_M
  rw [← measureReal_eq_zero_iff f]
  exact ⟨fun h ↦ tendsto_nhds_unique gap_converges h,fun h ↦ h ▸ gap_converges⟩

namespace Neighborhoods

variable (W : Neighborhoods)

/-- All the component sequences at a single parameter can be tested
after the regions have been prescribed. -/
@[expose] public def Thin (c : ℂ) : Prop :=
  ∀ U : ℕ → ↑components, Function.Injective U → (∀ n, c ∈ W.region (U n)) →
    Summable (fun n ↦ volume.real (U n).val / volume.real (W.region (U n)))

public theorem thin_ae : ∀ᵐ c : ℂ ∂volume, W.Thin c := by
  filter_upwards [W.exposure_finite] with c hc U inj hit
  have sm := (ENNReal.summable_toReal (f := fun u ↦ W.weight u c) hc.ne).comp_injective inj
  apply sm.congr
  intro i
  simp only [Function.comp_apply, weight,indicator_of_mem (hit i), ENNReal.toReal_div,
    measureReal_def]

/-- A linear loss in area ratio along the sequence is sufficient.
The constant, the sequence and the starting stage can all depend on c. -/
@[expose] public def LinearCover (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (K : ℝ), Function.Injective U ∧ 0 < K ∧
    (∀ n, c ∈ W.region (U n)) ∧ ∀ᶠ n in atTop,
      volume.real (W.region (U n)) ≤ K * ((n:ℝ)+1) * volume.real (U n).val

public theorem no_linear_cover {c : ℂ} (thin : W.Thin c) : ¬ W.LinearCover c := by
  rintro ⟨U,K,inj,hK,hit,le⟩
  have sm := (thin U inj hit).mul_left K
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually_nat sm ?_
  filter_upwards [le] with n hn
  have p : 0 < volume.real (W.region (U n)) :=
    ENNReal.toReal_pos (W.pos _) (W.finite _)
  rw [Nat.cast_add,Nat.cast_one,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/(n+1)),
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) p]
  linarith

public theorem linear_null : volume {c : ℂ | W.LinearCover c} = 0 := by
  have h : ∀ᵐ c : ℂ ∂volume, ¬ W.LinearCover c := W.thin_ae.mono fun _ h ↦ W.no_linear_cover h
  simpa [ae_iff] using h

/-- Exact support of the gap after discarding regular returns and all
points with a divergent sum of component fractions. -/
@[expose] public def survivors : Set ℂ :=
  {c | c ∈ residual ∧ Controlled c ∧ SlowRate c ∧ Degenerates c ∧ W.Thin c}

public theorem survivor_area : volume exceptional = volume W.survivors := by
  apply measure_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual, controlled_ae,
    W.thin_ae] with c e rate thin
  refine ⟨fun hc ↦ ?_,fun h ↦ e.mpr h.1⟩
  have h := e.mp hc
  exact ⟨h,rate hc.1,slowRate_of_controlled (rate hc.1),
    degenerates_of_thick h.2.2.2.1,thin⟩

public theorem gap_survivors : Tendsto gridGap atTop (𝓝 (volume.real W.survivors)) := by
  rw [measureReal_def,← W.survivor_area]
  exact gap_converges

/-- The coverage premise is the unresolved geometric input. -/
public theorem gap_zero_of_cover
    (cover : ∀ᵐ c : ℂ ∂volume, c ∈ exceptional → W.LinearCover c) :
    Tendsto gridGap atTop (𝓝 0) := by
  rw [gap_zero_iff]
  have h : ∀ᵐ c : ℂ ∂volume, c ∉ exceptional := by
    filter_upwards [cover, W.thin_ae] with c hcov thin hc
    exact W.no_linear_cover thin (hcov hc)
  simpa [ae_iff] using h

end Neighborhoods
end
end MandelbrotArea.Periods
