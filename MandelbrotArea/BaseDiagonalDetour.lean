module

public import MandelbrotArea.BaseDiagonalBasic
import MandelbrotArea.BaseDiagonalSkip
import MandelbrotArea.SingleCutAway

/-!
# Joining dual arcs along a walk avoiding one mark
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x z a c : ℂ} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}

/-- Every step has witnesses for all sufficiently late windows and tests.
Joining at intermediate vertices requires the rule only away from z. -/
public theorem Away.dual (d : Away (webGraph m x P β 0) z a c) (k : a ∈ labels m x) :
    ∀ᶠ i in atTop, ∀ᶠ l in atTop, ∀ D : C(ℂ,ℂ), Swept (labels m x) β i m D →
      (∀ ⦃a y c⦄, a ∈ labels m x → c ∈ labels m x → y ∈ labels m x → y ≠ z →
        DualArc (labels m x) (uncut (labels m x) β i m) (slit (β l)) a y →
        DualArc (labels m x) (uncut (labels m x) β i m) (slit (β l)) y c →
        DualArc (labels m x) (uncut (labels m x) β i m) (slit (β l)) a c) →
      a = c ∨ DualArc (labels m x) (uncut (labels m x) β i m) (slit (β l)) a c := by
  induction d with
  | refl => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => .inl rfl
  | next walk edge _ ih =>
    filter_upwards [ih,webGraph.dual edge] with i pre last
    filter_upwards [pre,last] with l start finish
    intro D sweep join
    have arc := finish D sweep
    right
    rcases start D sweep join with eq|prev
    · rwa [eq]
    exact join k (strand.ends edge).2 (strand.ends edge).1 walk.finish prev arc

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
