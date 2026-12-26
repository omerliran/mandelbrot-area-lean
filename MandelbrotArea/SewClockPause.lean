module

public import MandelbrotArea.SewClockBasic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Removing a final pause at an unmarked endpoint
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Path.Homotopy

variable {M : Set ℂ} {γ : C(I,ℂ)}

public theorem ClearArc.pause (g : ClearArc M γ) (a : γ 1 ∉ M) :
    Same M (splice γ (ContinuousMap.const I (γ 1)) rfl) γ := by
  let p : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  let r : C(I,I) := ⟨fun t => ⟨transReflReparamAux t, transReflReparamAux_mem_I t⟩,
    continuous_transReflReparamAux.subtype_mk _⟩
  have stop : ClearArc M (ContinuousMap.const I (γ 1)) := fun _ _ _ => a
  refine (g.reparam (g.join stop rfl a) r (Subtype.ext transReflReparamAux_zero)
    (Subtype.ext transReflReparamAux_one) ?_).symm
  intro t
  exact congrArg (fun u : Path (γ 0) (γ 1) => u t) (trans_refl_reparam p)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
