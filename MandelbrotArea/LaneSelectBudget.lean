module

public import MandelbrotArea.LaneSelectBasic
import Mathlib.Tactic.Linarith

/-!
# The total width remaining after threshold selection
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {θ : ℝ}

public theorem Layout.selected_bound [Fintype Idx] (S : Layout Idx) (a : 0 ≤ θ) :
    (∑ i, volume.real (S.rest i (S.selected θ))) ≤
      (Fintype.card Idx : ℝ) * (4 * Real.exp π + (32/5)*θ) := by
  have := Lane.finite S
  let _ := Fintype.ofFinite (Lane S)
  let D := Finset.univ.filter (fun k : Lane S × Bool => k ∉ S.selected θ)
  have cost : (∑ k ∈ D, (k.1.rep.span - 2)) ≤ (D.card : ℝ) * θ := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    exact (lt_of_not_ge (show ¬ θ ≤ k.1.rep.span - 2 from (Finset.mem_filter.mp hk).2)).le
  have count : (D.card : ℝ) ≤ 32/5 * Fintype.card Idx := by
    have b : (D.card : ℝ) ≤ Fintype.card (Lane S × Bool) :=
      Nat.cast_le.mpr (Finset.card_le_univ D)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at b
    linarith only [b,Lane.card S]
  rw [S.rest_total]
  exact (add_le_add S.omitted (cost.trans (mul_le_mul_of_nonneg_right count a))).trans_eq
    (by ring)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
