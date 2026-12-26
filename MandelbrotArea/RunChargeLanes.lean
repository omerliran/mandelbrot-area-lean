module

public import MandelbrotArea.RunChargeBasic
import Mathlib.Tactic.NormNum

/-!
# A long passage determines directed lanes in both layouts
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ} {B S : Layout (Fin (m+1))} {α₀ : Fin (m+1) → ℝ}
  {ε : ℝ} {γ : C(I,ℂ)}

public theorem ThinEnds.long_lanes (a : ThinEnds B S α₀ ε) (e : ε ≤ 1/100)
    (R : Passage S) (w : ByEnds R.start R.finish γ) (t : 6 ≤ R.span) :
    (∃ l : Lane B × Bool, Lane.carries l γ) ∧
    ∃ l : Lane S × Bool, Lane.carries l γ ∧ l.1.rep.span = R.span := by
  obtain ⟨_,u⟩ := a.toNestedEnds.lift
  obtain ⟨l,b⟩ := a.base_class u e R t
  obtain ⟨k,r⟩ := Lane.exhaustive R (lt_of_lt_of_le (by norm_num) t)
  have h := r.trans (Lane.located k)
  exact ⟨⟨l,(Lane.located l).ends.mp ((b γ).mp w)⟩,
    k,h.ends.mp w,((Passage.span_eq h).trans (Lane.station_span k)).symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
