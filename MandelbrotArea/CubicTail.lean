module

public import MandelbrotArea.CubicMajorant
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Geometric error for the full period-three contribution

A single bound holds for all three components together. The cutoff N
keeps coefficients of orders 1 through N.
-/

open Filter Set Metric Function MeasureTheory MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace Label

@[expose] public def partialArea (n : ℕ) :=
  ∑ a : Label, ∑ i ∈ Finset.range n, a.mass i

public theorem tail (a : Label) (n : ℕ) :
    volume.real a.comp.val - (∑ i ∈ Finset.range n, a.mass i) ∈
      Icc 0 ((π/4) * (16/225)^n * (1-16/225)⁻¹) := by
  have r := (hasSum_nat_add_iff' n).mpr a.mass_sum
  have b := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 16/225)
    (by norm_num)).mul_left ((π/4)*(16/225)^n)
  refine ⟨r.nonneg (fun i ↦ by unfold mass; positivity),sub_nonneg.mp ((b.sub r).nonneg ?_)⟩
  intro i
  rw [sub_nonneg,mul_assoc,← pow_add,add_comm n]
  exact a.majorant _

public theorem certified (n : ℕ) :
    Periods.area 3 - partialArea n ∈ Icc 0 (π*(16/225)^n) := by
  rw [area_three,partialArea,← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun a _ ↦ (a.tail n).1,?_⟩
  apply (Finset.sum_le_sum fun (a : Label) (_ : a ∈ Finset.univ) ↦ (a.tail n).2).trans
  rw [Finset.sum_const,Finset.card_univ,three_labels,nsmul_eq_mul]
  push_cast
  linarith [show 0 ≤ π*(16/225)^n by positivity]

end Label

end
end MandelbrotArea.Three
