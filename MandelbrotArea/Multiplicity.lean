module

public import MandelbrotArea.Successive
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Coverage without a prescribed depth

At scale n we can choose completely new regions. If each region has
area at most K n times the component area then almost no parameter
belongs to n such regions at every sufficiently large scale.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods
noncomputable section

namespace Neighborhoods

variable (W : ℕ → Neighborhoods)

@[expose] public def summand (n : ℕ) (U : ↑components) : ℂ → ℝ≥0∞ :=
  ((W n).region U).indicator (fun _ ↦ ENNReal.ofReal (n:ℝ)⁻¹)

private lemma meas (n : ℕ) (U : ↑components) : Measurable (summand W n U) :=
  measurable_const.indicator ((W n).measurable U)

private lemma single_bound {K : ℝ} (p : 0 < K)
    (h : ∀ n : ℕ, 0 < n → ∀ U : ↑components,
      volume.real ((W n).region U) ≤ K*n*volume.real U.val)
    (n : ℕ) (U : ↑components) :
    ∫⁻ c in M, summand W n U c ∂volume ≤ ENNReal.ofReal K * volume U.val := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [summand,lintegral_indicator ((W n).measurable U),setLIntegral_const]
  rcases n.eq_zero_or_pos with rfl | pos
  · simp
  have t := h n pos U
  have f := measure_ne_top_of_subset (component_sub U) Interior.finite_M
  conv_lhs => rhs; rw [← ENNReal.ofReal_toReal ((W n).finite U)]
  conv_rhs => rhs; rw [← ENNReal.ofReal_toReal f]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul p.le]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_left_comm]
  simpa only [measureReal_def,mul_assoc] using t

private lemma single_limit (U : ↑components) :
    Tendsto (fun n ↦ ∫⁻ c in M, summand W n U c ∂volume) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (volume.real M / n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (volume.real M))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) ?_
  intro n
  have le : summand W n U ≤ fun _ ↦ ENNReal.ofReal (n:ℝ)⁻¹ :=
    indicator_le_self ((W n).region U) _
  apply (lintegral_mono le).trans
  dsimp only
  rw [setLIntegral_const,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),
    measureReal_def,ENNReal.ofReal_toReal Interior.finite_M]

/-- Vanishing mean multiplicity after division by n. -/
public theorem mean_limit {K : ℝ} (p : 0 < K)
    (h : ∀ n : ℕ, 0 < n → ∀ U : ↑components,
      volume.real ((W n).region U) ≤ K*n*volume.real U.val) :
    Tendsto (fun n ↦ ∫⁻ c in M, ∑' U, summand W n U c ∂volume) atTop (𝓝 0) := by
  let _ : MeasurableSpace ↑components := ⊤
  let _ : MeasurableSingletonClass ↑components := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have f : ∫⁻ U : ↑components, ENNReal.ofReal K * volume U.val ∂Measure.count ≠ ∞ := by
    rw [lintegral_count,ENNReal.tsum_mul_left,component_sum]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top_of_subset all_subset Interior.finite_M)
  have t := tendsto_lintegral_of_dominated_convergence
    (μ := Measure.count) (F := fun n U ↦ ∫⁻ c in M, summand W n U c ∂volume)
    (f := fun _ ↦ 0) _ (fun _ ↦ measurable_of_countable _)
    (fun n ↦ Eventually.of_forall (single_bound W p h n)) f
    (Eventually.of_forall (single_limit W))
  simp only [lintegral_count,tsum_zero] at t
  simp_rw [lintegral_tsum (fun U ↦ (meas W _ U).aemeasurable)]
  exact t

private lemma many {c : ℂ} {n : ℕ} (p : 0 < n) (s : Finset ↑components)
    (card : s.card = n) (h : ∀ U ∈ s, c ∈ (W n).region U) :
    1 ≤ ∑' U, summand W n U c := by
  refine le_trans ?_ (ENNReal.sum_le_tsum s)
  rw [Finset.sum_congr (g := fun _ ↦ ENNReal.ofReal (n:ℝ)⁻¹) rfl
    (fun U hu ↦ indicator_of_mem (h U hu) _),Finset.sum_const,card,nsmul_eq_mul,
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top n)]

/-- The sets of n components may vary arbitrarily with n and c. -/
public theorem sparse {K : ℝ} (p : 0 < K)
    (h : ∀ n : ℕ, 0 < n → ∀ U : ↑components,
      volume.real ((W n).region U) ≤ K*n*volume.real U.val) :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → ¬ (∀ᶠ n in atTop, ∃ s : Finset ↑components,
      s.card = n ∧ ∀ U ∈ s, c ∈ (W n).region U) := by
  let H (n : ℕ) (c : ℂ) := ∑' U, summand W n U c
  have m (n : ℕ) : Measurable (H n) := Measurable.tsum (meas W n)
  have f : ∫⁻ c in M, liminf (fun n ↦ H n c) atTop ∂volume = 0 :=
    le_zero_iff.mp ((lintegral_liminf_le m).trans_eq (mean_limit W p h).liminf_eq)
  rw [← ae_restrict_iff' M_measurable]
  filter_upwards [(lintegral_eq_zero_iff (Measurable.liminf m)).mp f] with c hc hit
  have pos : 1 ≤ liminf (fun n ↦ H n c) atTop := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hit,eventually_gt_atTop 0] with n hn np
    obtain ⟨s,hcard,mem⟩ := hn
    exact many W np s hcard mem
  exact one_ne_zero (le_zero_iff.mp (pos.trans_eq hc))

end Neighborhoods
end
end MandelbrotArea.Periods
