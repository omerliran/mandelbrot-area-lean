module

public import MandelbrotArea.SweepRadialBasic

/-!
# Inverting a closed mark chart away from the pole
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {D : Set ℂ} {a : ℝ} {C : ℂ → ℂ}

public theorem ClosedChart.invert_at (d : ClosedChart C D)
    (p : (a : ℂ) ∉ D) :
    ClosedChart (invertAt a ∘ C) (invertAt a '' D) := by
  refine d.compose (U := {(a : ℂ)}ᶜ) isClosed_singleton.isOpen_compl ?_ ?_ (invertAt_inj a).injOn
  · intro z hz
    exact fun e : z = (a : ℂ) => p (e ▸ hz)
  · intro z hz
    exact (analyticAt_id.sub (analyticAt_const (v := (a : ℂ)))).inv
      (sub_ne_zero.mpr (show z ≠ (a : ℂ) from hz))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
