module

public import MandelbrotArea.PathScaleBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total cost of the successive rejection tests
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {d h : ℕ} {y ω : ℝ}

public theorem cutoff_sum (a : 0 < d) (b : 0 < h) (p : 0 ≤ y) (w : 0 < ω) :
    (∑ i : Fin h, (poolBound d h i:ℝ) * (d:ℝ) *
      (y * (4 * Real.exp π + (32/5)*widthCut d h ω i))) ≤
      y * (cutoffCost d h + ω/200) := by
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr b
  have term (i : Fin h) :
      (poolBound d h i:ℝ) * (d:ℝ) * (y * (4 * Real.exp π + (32/5)*widthCut d h ω i)) =
        y * (4 * Real.exp π * d * (poolBound d h i:ℝ) + (32/(5*1400))*ω/h) := by
    have qp : (0:ℝ) < choiceQuota d h i := Nat.cast_pos.mpr (quota_pos a b i)
    unfold widthCut
    field_simp
    simp only [choiceQuota, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) p
  linarith only [w]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
