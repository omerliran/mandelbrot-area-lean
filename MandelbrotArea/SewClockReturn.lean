module

public import MandelbrotArea.SewClockBasic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Cancelling an unmarked path traversed backwards and forwards
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M : Set ℂ} {γ : C(I,ℂ)}

public theorem back_cancel (g : ∀ t, γ t ∉ M) :
    Same M (splice (backPath γ) γ (backPath_one γ)) (ContinuousMap.const I (γ 1)) := by
  let p : Path (γ 0) (γ 1) := ⟨γ,rfl,rfl⟩
  let F := Path.Homotopy.reflSymmTrans p
  apply Same.symm
  refine same_square F F.continuous F.toHomotopy.apply_zero F.toHomotopy.apply_one
    F.source F.target ?_
  intro z _ _
  exact g (unitInterval.symm ⟨Path.Homotopy.reflTransSymmAux z,
    Path.Homotopy.reflTransSymmAux_mem_I z⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
