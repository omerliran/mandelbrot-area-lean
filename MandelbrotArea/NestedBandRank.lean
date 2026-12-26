module

public import MandelbrotArea.NestedBandBasic
import Mathlib.Tactic.Linarith

/-!
# Comparing strip heights by the ranks of two sides
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {z : ℂ}

public theorem Side.rank_sum (X Y : Side S) (h : X.arc ≠ Y.arc) (m : z ∈ disk) :
    X.rank z + Y.rank z < 0 := by
  obtain ⟨p,q,k,d⟩ := X.orient.opposed Y.orient (X.apart Y h)
  have b := d.first.up m
  have c := sub_pos.mpr d.far
  unfold rank
  rw [← mul_lt_mul_iff_right₀ (mul_pos c b),mul_zero,mul_add,d.rank m rfl,rankAt,
    mul_assoc,mul_div_cancel₀ _ b.ne',Complex.sq_norm,Complex.normSq_apply]
  linarith only [sq_nonneg ((target X.left X.right z).re + p),
    sq_nonneg (target X.left X.right z).im,mul_pos d.near_pos c]

public theorem Side.rank_place (X : Side S) (m : z ∈ disk) :
    X.rank z = Real.cos (π*(X.place z).im) / Real.sin (π*(X.place z).im) := by
  have a := X.orient.strip_rank (X.orient.to_band m)
  rw [X.orient.inverse.1 m] at a
  exact a

end MandelbrotArea.Periods.Renorm.Coverage.Surface
