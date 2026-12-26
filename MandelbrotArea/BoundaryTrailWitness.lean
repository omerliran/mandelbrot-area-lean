module

public import MandelbrotArea.BoundaryTrailBasic

/-!
# Witnesses for the path to the first marked value
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

/-- Paths in the last cut containing the first marked value, for some
weak frame and some admissible source radius. -/
@[expose] public def starts (b : Sizes) (m n : ℕ) (x : ℂ) : Set C(I,ℂ) :=
  {γ | ∃ ψ φ, Weak b m n x ψ φ ∧ ∃ r : ℝ, b.r < r ∧ r < 1 ∧ ∃ d : ℕ, n ≤ d ∧
    FirstOut m x (ψ '' ball 0 r) d ∧
    γ ∈ trails 0 ((mark m 1).eval x) (terminal m x (ψ '' ball 0 r) d)}

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
