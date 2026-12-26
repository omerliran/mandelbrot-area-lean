module

public import MandelbrotArea.PathScaleBasic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Loss from paths reaching the visit limit
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {d : ℕ} {y ω : ℝ}

public theorem visit_loss (a : 0 < d) (h : ℕ) (p : 0 ≤ y) (w : 0 < ω) :
    (poolBound d h h:ℝ) * (d:ℝ) * (y * ω) / (visitLimit d h:ℝ)^2 ≤ y * (ω/200) := by
  have one : (1:ℝ) ≤ visitLimit d h := Nat.one_le_cast.mpr (limit_pos a h)
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le one) 2)]
  calc
    _ = y * (ω/200) * (visitLimit d h:ℝ) := by
      rw [visitLimit,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ one (by decide)) (by positivity)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
