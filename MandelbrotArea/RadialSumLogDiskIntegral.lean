module

public import MandelbrotArea.RadialSumLogDiskIndicator
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A two-circle formula for the entire attracting area
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
public lemma measured_mean {P : ℂ → ℂ → ℂ}
    (a : Continuous (fun x : ℂ × ℂ ↦ P x.1 x.2)) (r : ℝ) :
    Measurable (fun c ↦ circleAverage (fun w ↦ Real.log ‖P w c‖) 0 r) := by
  let F := fun (c : ℂ) (t : ℝ) ↦ Real.log ‖P (circleMap 0 r t) c‖
  have q : Continuous (fun x : ℂ × ℝ ↦ (circleMap 0 r x.2,x.1)) :=
    ((continuous_circleMap 0 r).comp continuous_snd).prodMk continuous_fst
  have b : StronglyMeasurable (uncurry F) := (a.comp q).norm.measurable.log.stronglyMeasurable
  have d := (b.integral_prod_right (ν:=volume.restrict (Ioc 0 (2*π)))).measurable
  simp only [Real.circleAverage_def,intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2*π by positivity)]
  exact d.const_smul (2*π)⁻¹

public theorem measured (n : ℕ) (r : ℝ) : Measurable (circle n r) :=
  measured_mean (P:=equation n) (NeutralCycle.joint n) r

public theorem measurable_density (n : ℕ) : Measurable (density n) :=
  (Finset.measurable_fun_sum (Finset.Icc 1 n)
    (fun i _ ↦ (measured i 1).sub (measured i (Real.exp (-1))))).div_const _

public theorem integrable_majorant :
    Integrable (attracting.indicator (1 : ℂ → ℝ)) volume :=
  (integrable_indicator_iff attracting_open.measurableSet).mpr
    (integrableOn_const (measure_ne_top_of_subset all_subset Interior.finite_M))

public theorem dominated (n : ℕ) (c : ℂ) :
    ‖density n c‖ ≤ attracting.indicator 1 c := by
  have h := (indicator c).1 n
  rw [Real.norm_of_nonneg h.1]
  exact h.2

public lemma density_integrable (n : ℕ) : Integrable (density n) volume :=
  integrable_majorant.mono' (measurable_density n).aestronglyMeasurable
    (Eventually.of_forall (dominated n))

/-- An exact area limit involving the orbit resultant evaluated
on two circles. There is no component, period selector or
vanishing radius in the sequence of integrals. -/
public theorem area_limit :
    Tendsto (fun n ↦ ∫ c : ℂ, density n c) atTop (𝓝 (volume.real attracting)) := by
  rw [← integral_indicator_one attracting_open.measurableSet]
  exact tendsto_integral_of_dominated_convergence _ (fun n ↦
    (measurable_density n).aestronglyMeasurable) integrable_majorant
    (fun n ↦ Eventually.of_forall (dominated n)) (Eventually.of_forall fun c ↦ (indicator c).2)

public theorem finite_lower (n : ℕ) :
    (∫ c : ℂ, density n c) ≤ volume.real attracting := by
  rw [← integral_indicator_one attracting_open.measurableSet]
  exact integral_mono (density_integrable n) integrable_majorant fun c ↦ ((indicator c).1 n).2

end
end MandelbrotArea.Periods.RadialSum.LogDisk
