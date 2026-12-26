module

public import MandelbrotArea.PathScaleBasic

/-!
# Monotonicity and normalization of the threshold schedule
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {d h : ℕ} {ω : ℝ}

public theorem cutoff_pos (a : 0 < d) (b : 0 < h) (w : 0 < ω) (i : ℕ) :
    0 < widthCut d h ω i :=
  div_pos w (Nat.cast_pos.mpr (quota_pos a b i))

public theorem quota_width (a : 0 < d) (b : 0 < h) (ω : ℝ) (i : ℕ) :
    (choiceQuota d h i:ℝ) * widthCut d h ω i = ω :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (quota_pos a b i)).ne'

public theorem pool_mono (d h : ℕ) : Monotone (poolBound d h) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [poolBound]
  exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _))

public theorem cutoff_antitone (a : 0 < d) (b : 0 < h) (w : 0 < ω) :
    Antitone (widthCut d h ω) := by
  intro i j ij
  exact div_le_div_of_nonneg_left w.le (Nat.cast_pos.mpr (quota_pos a b i))
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (1400*d*h) (pool_mono d h ij)))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
