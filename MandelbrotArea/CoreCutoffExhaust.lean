module

public import MandelbrotArea.CoreCutoffAssembly
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Extending uniform integral bounds from compact subsets of a closed set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {T : Set ℂ} {H₀ : ℂ → ℝ} {p : ℝ}

public theorem closed_budget (a : IsClosed T) (n : ∀ x, 0 ≤ H₀ x)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ T →
      IntegrableOn H₀ K ∧ (∫ x in K, H₀ x) ≤ p) :
    IntegrableOn H₀ T ∧ (∫ x in T, H₀ x) ≤ p := by
  have cov : AECover (volume.restrict T) atTop (fun j : ℕ => closedBall (0:ℂ) j) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have b (j : ℕ) : IntegrableOn H₀ (closedBall (0:ℂ) j) (volume.restrict T) ∧
      (∫ x in closedBall (0:ℂ) j, H₀ x ∂volume.restrict T) ≤ p := by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall]
    exact h _ ((isCompact_closedBall _ _).inter_right a) inter_subset_right
  have lim := Eventually.of_forall (f := (atTop : Filter ℕ)) (fun j => (b j).2)
  have u := cov.integrable_of_integral_bounded_of_nonneg_ae p (fun j => (b j).1)
    (Eventually.of_forall n) lim
  exact ⟨u, le_of_tendsto (cov.integral_tendsto_of_countably_generated u) lim⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
