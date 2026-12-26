module

public import MandelbrotArea.RailRootBasic

/-!
# Agreement on the intersections of a rail with its connectors
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A B : Set ℂ} {γ : C(I,ℂ)} {f g j l x₀ : ℂ → ℂ}

public theorem Rail.meet (h : Rail A B γ)
    (u : EqOn f j A) (v : EqOn f l B) (w : EqOn g x₀ (range γ))
    (b : x₀ (γ 0) = j (γ 0)) (t : x₀ (γ 1) = l (γ 1)) :
    EqOn f g ((A ∪ B) ∩ range γ) := by
  rintro _ ⟨m, ⟨s,rfl⟩⟩
  rw [w (mem_range_self s)]
  rcases m with e | e
  · rw [u e, h.low s e, b]
  · rw [v e, h.high s e, t]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
