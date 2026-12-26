module

public import MandelbrotArea.RootStepBasic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

/-!
# Lifting an avoiding path from a specified square root
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a x : ℂ} {γ : C(I,ℂ)}

public theorem rootStep_lift (c : ∀ t, γ t ≠ a) (e : x ^ 2 = γ 0 - a) :
    ∃ y, RootStep a γ x y := by
  have v : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  let _ : ContractibleSpace I := v.contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  let _ : LocallyPathConnectedSpace I := v.locallyPathConnectedSpace
  let F : C(I,ℂ) := ⟨fun t => γ t - a, γ.continuous.sub continuous_const⟩
  have n (t : I) : F t ≠ 0 := sub_ne_zero.mpr (c t)
  obtain ⟨ρ, ⟨start, lift⟩, _⟩ := (isCoveringMapOn_npow 2 (𝕜 := ℂ) (by norm_num)
    ).existsUnique_continuousMap_lifts F (a₀ := 0) (e₀ := x) e n
  exact ⟨ρ 1, ρ, start, rfl, fun t => congrFun lift t⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
