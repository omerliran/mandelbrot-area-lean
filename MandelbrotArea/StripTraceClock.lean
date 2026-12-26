module

public import MandelbrotArea.StripTraceBasic
import Mathlib.Topology.Order.ProjIcc

/-!
# Inverting physical time on an open segment

For either orientation, the affine inverse takes interior points into
the open unit interval, so the projection to the closed interval does
not change its value.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b t : ℝ}

public theorem stripTime_cont (a b : ℝ) : Continuous (stripTime a b) :=
  continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const (b-a))

private theorem strip_fraction (u : t ∈ Ioo (min a b) (max a b)) :
    b - a ≠ 0 ∧ (t-a)/(b-a) ∈ Ioo (0:ℝ) 1 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h] at u
    have p := sub_pos.mpr (u.1.trans u.2)
    exact ⟨p.ne',div_pos (sub_pos.mpr u.1) p,(div_lt_one p).mpr (sub_lt_sub_right u.2 a)⟩
  · rw [min_eq_right h,max_eq_left h] at u
    have p := sub_neg.mpr (u.1.trans u.2)
    exact ⟨p.ne,div_pos_of_neg_of_neg (sub_neg.mpr u.2) p,
      (div_lt_one_of_neg p).mpr (sub_lt_sub_right u.1 a)⟩

public theorem stripTime_in (u : t ∈ Ioo (min a b) (max a b)) :
    stripTime a b t ∈ Ioo (0:I) 1 := by
  have p := (strip_fraction u).2
  rw [stripTime,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self p)]
  exact p

public theorem leafTime_stripTime (u : t ∈ Ioo (min a b) (max a b)) :
    leafTime a b (stripTime a b t) = t := by
  obtain ⟨q,p⟩ := strip_fraction u
  rw [leafTime,stripTime,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self p)]
  exact (congrArg (a + ·) (mul_div_cancel₀ (t-a) q)).trans (add_sub_cancel _ _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
