module

public import MandelbrotArea.RadialSumLogDiskIntegral
public import MandelbrotArea.RadialSumLogDiskJoint
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The two-circle supremum and the area endpoints
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
/-- This supremum contains only the universal resultant and fixed
integrals. It is an infinite operation. -/
@[expose] public def value : ℝ := ⨆ n : ℕ, ∫ c : ℂ, density n c

public theorem value_area : value = volume.real attracting := by
  have b : BddAbove (Set.range (fun n ↦ ∫ c : ℂ, density n c)) :=
    ⟨_,forall_mem_range.mpr finite_lower⟩
  exact le_antisymm (ciSup_le finite_lower)
    (le_of_tendsto area_limit (Eventually.of_forall fun n ↦ le_ciSup b n))

public theorem value_derivative : value = π * derivWithin total (Iic 1) 1 := by
  rw [attracting_area,value_area]

public theorem value_radial :
    ∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w = -2 * (value:ℂ) := by
  rw [radial_sum,← value_derivative]
  push_cast
  rfl

public theorem value_lambert :
    Tendsto (fun t ↦ 2*L t - 4*L (t^2)) (𝓝[<] 1) (𝓝 value) := by
  rw [value_area,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem exact_gap : volume.real M - value = volume.real exceptional := by
  rw [value_area,exceptional,measureReal_sdiff all_subset (MeasurableSet.iUnion measurable_test)
    Interior.finite_M]
  rfl

public theorem value_full :
    F 1 = 1 - value/π ↔ volume exceptional = 0 := by
  rw [value_area,attracting,← Grid.sum_area]
  exact full_measure_iff

end
end MandelbrotArea.Periods.RadialSum.LogDisk
