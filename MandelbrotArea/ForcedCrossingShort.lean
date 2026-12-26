module

public import MandelbrotArea.ForcedCrossingBasic

/-!
# Short walks avoid a distant vertex

Every prefix of a walk shorter than the lower bound for reaching
a vertex avoids that vertex, including its own endpoint.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R : A → A → Prop} {a y c z : A} {n l : ℕ}

public theorem MinimumSteps.prev (h : MinimumSteps R a (n+1) z) (e : R y z) :
    MinimumSteps R a n y := by
  intro l w
  exact Nat.le_of_succ_le_succ (h (w.next e))

public theorem MinimumSteps.omit (h : MinimumSteps R a n z)
    (w : Steps R a l c) (d : l < n) : Away R z a c := by
  have missed {b : A} {j : ℕ} (p : Steps R a j b) (q : j < n) : b ≠ z := by
    rintro rfl
    exact q.not_ge (h p)
  induction w with
  | refl => exact .refl (missed .refl d)
  | next p e ih => exact (ih (Nat.lt_of_succ_lt d)).next e (missed (p.next e) d)

end MandelbrotArea.Periods.Renorm.Coverage.Windows
