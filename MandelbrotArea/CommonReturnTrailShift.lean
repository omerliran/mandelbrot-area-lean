module

public import MandelbrotArea.CommonReturnTrails
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.FunProp

/-!
# Joint continuity of endpoint adjustments
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {x : ℂ} {γ : C(I,ℂ)} {a' c' : ℂ → ℂ}

/-- The two endpoint corrections depend jointly continuously on the
parameter and the uncorrected path. -/
public theorem shift_continuous (d : Continuous a') (e : Continuous c') (x : ℂ) :
    Continuous (fun v : ℂ × C(I,ℂ) => shiftPath a' c' x v.1 v.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [shiftPath,ContinuousMap.coe_mk]
  fun_prop

public theorem shift_ends (s : γ 0 = a' x) (t : γ 1 = c' x) (y : ℂ) :
    shiftPath a' c' x y γ 0 = a' y ∧ shiftPath a' c' x y γ 1 = c' y := by
  simp [shiftPath,s,t]

public theorem shift_self (a' c' : ℂ → ℂ) (x : ℂ) (γ : C(I,ℂ)) :
    shiftPath a' c' x x γ = γ := by
  ext t
  simp [shiftPath]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
