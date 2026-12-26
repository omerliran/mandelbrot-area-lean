module

public import MandelbrotArea.EndStripBasic
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Continuous logarithms of one on a connected set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {V : Set ℂ} {x y : ℂ} {f : ℂ → ℂ}

public theorem constant_log (k : IsPreconnected V) (c : ContinuousOn f V)
    (e : ∀ z ∈ V, Complex.exp (f z) = 1) (i : x ∈ V) (j : y ∈ V) : f x = f y :=
  Complex.isCoveringMap_exp.constOn_of_comp k c
    (fun a ha b hb => Subtype.ext ((e a ha).trans (e b hb).symm)) i j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
