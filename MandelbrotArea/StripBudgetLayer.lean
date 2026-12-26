module

public import MandelbrotArea.StripBudgetBasic

/-!
# An integral bound from a finite sum of superlevel measures
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Λ : Type} {V : ℂ → ℝ}

public theorem finite_layer_bound [Fintype Λ] {w : Λ → ℂ → ℝ} {μ : Λ → Measure ℂ}
    (v : Measurable V) (n : ∀ y, 0 ≤ V y) (m : ∀ i, Measurable (w i))
    (p : ∀ i z, 0 ≤ w i z)
    (e : ∀ t : ℝ, 0 < t → volume {y | t < V y} ≤ ∑ i, μ i {z | t < w i z}) :
    (∫⁻ y, ENNReal.ofReal (V y)) ≤ ∑ i, ∫⁻ z, ENNReal.ofReal (w i z) ∂μ i := by
  let D (i : Λ) (t : ℝ) := μ i {z | t < w i z}
  have anti (i : Λ) : Antitone (D i) :=
    fun _ _ h => measure_mono (fun _ b => lt_of_le_of_lt h b)
  rw [lintegral_eq_lintegral_meas_lt volume (Eventually.of_forall n) v.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), ∑ i, D i t :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => e t ht)
    _ = ∑ i, ∫⁻ t in Ioi (0:ℝ), D i t :=
      lintegral_finsetSum Finset.univ (fun i _ => (anti i).measurable)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (lintegral_eq_lintegral_meas_lt (μ i)
        (Eventually.of_forall (p i)) (m i).aemeasurable).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
