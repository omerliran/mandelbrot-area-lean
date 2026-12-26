module

public import MandelbrotArea.TipCountBasic

/-!
# Separating the first critical visit from the remaining orbit
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

public theorem criticalTimes_step (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (a : ℂ) :
    (criticalTimes x P (j+1) a).card =
      (criticalTimes x P j ((P ∘ quad x) a)).card + if a = 0 then 1 else 0 := by
  rw [criticalTimes,criticalTimes,Finset.card_filter,Finset.card_filter,Finset.sum_range_succ']
  rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
