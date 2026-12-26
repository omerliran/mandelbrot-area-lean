module

public import MandelbrotArea.StripMeanIdentity
public import MandelbrotArea.StripMeanInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Width comparison and the sign of a covering increment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {h H p q r s t x y a b : ℝ} {z : ℂ}

/-- Comparison in both directions when the lifted image contains
an entire horizontal substrip. -/
public theorem StripShift.compare (d : StripShift f 1 p q) (e : 0 < q)
    (i : InjOn f (band 1)) (m : MapsTo f (band 1) (band 1)) (l : a < b)
    (k : {w : ℂ | a < w.im ∧ w.im < b} ⊆ f '' band 1) :
    (b-a)*p ≤ q ∧ q ≤ p := by
  obtain ⟨g,t,u⟩ := d.inverse e i k
  exact ⟨by simpa using t.width (sub_pos.mpr l) u,by simpa using d.width zero_lt_one m⟩

/-- Orientation and degree control without identifying a winding
number first. If the increment is an integral number of target turns,
at least one such turn is required. -/
public theorem StripShift.period_bound {n : ℤ} (e : 0 < q)
    (d : StripShift f 1 p (n*q)) (m : MapsTo f (band 1) (band 1))
    (b : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo f (band δ) (band ε)) :
    0 < n ∧ q ≤ p := by
  have a : 0 < (n:ℝ) := pos_of_mul_pos_left (d.positive zero_lt_one m b) e.le
  have i : 0 < n := by exact_mod_cast a
  have k : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  exact ⟨i,(le_mul_of_one_le_left e.le k).trans (by simpa using d.width zero_lt_one m)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
