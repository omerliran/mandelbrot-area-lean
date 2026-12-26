module

public import MandelbrotArea.HeightDeficitBasic
import Mathlib.Tactic.FunProp

/-!
# Lower bound for the mean height of a nonnegative strip shift
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {p q t : ℝ}

public theorem StripShift.mean_lower (d : StripShift f 1 p q)
    (u₀ : ∀ z ∈ band 1, 0 ≤ (f z).im) (a₀ : t ∈ Ioo 0 1) :
    t*q ≤ heightIntegral f p t := by
  have m : Ioo 0 1 ⊆ {s : ℝ | (t-s)*q ≤ heightIntegral f p t} := by
    intro s hs
    have nn : 0 ≤ heightIntegral f p s :=
      intervalIntegral.integral_nonneg d.pos.le (fun x _ => u₀ _ (line_mem hs x))
    exact (d.difference hs a₀).symm.le.trans (sub_le_self _ nn)
  have c := closure_minimal m (isClosed_le (by fun_prop) continuous_const)
  rw [closure_Ioo zero_ne_one] at c
  have bound : (t-0)*q ≤ heightIntegral f p t := c (left_mem_Icc.mpr zero_le_one)
  simpa only [sub_zero] using bound

end MandelbrotArea.Periods.Renorm.Coverage.Surface
