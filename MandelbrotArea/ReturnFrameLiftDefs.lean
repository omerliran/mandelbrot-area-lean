module

public import MandelbrotArea.ReturnFrameBasic

/-!
# Translation of a compactly restricted target chart
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

/-- Move the target by the displacement of the first normalized return value. -/
@[expose] public def moving (m : ℕ) (φ : ℂ → ℂ) (s : ℝ) (x y w : ℂ) :=
  φ ((s:ℂ)*w) + ((mark m 1).eval y - (mark m 1).eval x)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
