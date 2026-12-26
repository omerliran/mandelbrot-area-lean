module

public import MandelbrotArea.CapClockBasic

/-!
# Interior times along the three pieces of a cap clock
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b t : I}

public theorem timePart_left (a₀ : 0 < a) (a₁ : a < 1) (p : t ≠ 0) :
    timePart 0 a t ∈ Ioo (0:I) 1 := by
  have u : 0 < t.val := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr p)
  change AffineMap.lineMap (0:ℝ) a.val t.val ∈ Ioo (0:ℝ) 1
  rw [AffineMap.lineMap_apply_ring,mul_zero,zero_add]
  exact ⟨mul_pos u (unitInterval.coe_pos.mpr a₀),
    (mul_lt_of_lt_one_right u (unitInterval.coe_lt_one.mpr a₁)).trans_le t.2.2⟩

public theorem timePart_right (b₀ : 0 < b) (b₁ : b < 1) (p : t ≠ 0) :
    timePart 1 b t ∈ Ioo (0:I) 1 := by
  have u : 0 < t.val := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr p)
  change AffineMap.lineMap (1:ℝ) b.val t.val ∈ Ioo (0:ℝ) 1
  rw [AffineMap.lineMap_apply_ring,mul_one]
  refine ⟨add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2)
    (mul_pos u (unitInterval.coe_pos.mpr b₀)),?_⟩
  exact (add_lt_add_right (mul_lt_of_lt_one_right u (unitInterval.coe_lt_one.mpr b₁))
    (1-t.val)).trans_eq (sub_add_cancel 1 t.val)

public theorem timePart_mid (p : a ∈ Ioo (0:I) 1) (q : b ∈ Ioo (0:I) 1) (t : I) :
    timePart a b t ∈ Ioo (0:I) 1 := by
  change AffineMap.lineMap a.val b.val t.val ∈ Ioo (0:ℝ) 1
  exact (convex_Ioo (0:ℝ) 1).lineMap_mem p q t.property

public theorem timePart_mem (p : a ≤ b) (t : I) : timePart a b t ∈ Icc a b := by
  change AffineMap.lineMap a.val b.val t.val ∈ Icc a.val b.val
  exact (convex_Icc a.val b.val).lineMap_mem ⟨le_rfl,p⟩ ⟨p,le_rfl⟩ t.property

end MandelbrotArea.Periods.Renorm.Coverage.Surface
