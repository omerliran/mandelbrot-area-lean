module

public import MandelbrotArea.WindowTransferBasic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Splits

/-!
# Splitting off the interior roots of the window polynomial
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

public theorem inside_mem {D : Set ℂ} {P : ℂ[X]} {z : ℂ} (p : P ≠ 0) :
    z ∈ inside D P ↔ z ∈ D ∧ P.eval z = 0 := by
  rw [inside,Multiset.mem_filter,mem_roots p,and_comm]
  rfl

public theorem inside_factor {D : Set ℂ} {P : ℂ[X]} (p : P ≠ 0) :
    ∃ Q : ℂ[X], (∀ z ∈ D, Q.eval z ≠ 0) ∧
      ∀ z : ℂ, P.eval z = Q.eval z * ((inside D P).map (fun w ↦ z-w)).prod := by
  let R := P.roots.filter (· ∉ D)
  let Q := C P.leadingCoeff * (R.map (fun w ↦ X - C w)).prod
  have ev (z : ℂ) : Q.eval z = P.leadingCoeff * (R.map (fun w ↦ z-w)).prod := by
    simp [Q,eval_multiset_prod,Multiset.map_map]
  refine ⟨Q,?_,?_⟩
  · intro z hz
    rw [ev]
    refine mul_ne_zero (leadingCoeff_ne_zero.mpr p) ?_
    intro e
    obtain ⟨w,hw,eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
    exact (Multiset.mem_filter.mp hw).2 (sub_eq_zero.mp eq ▸ hz)
  · intro z
    have decomp : P.roots = R + inside D P := by
      rw [add_comm]
      exact (Multiset.filter_add_not (· ∈ D) P.roots).symm
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots,ev,decomp,Multiset.map_add,
      Multiset.prod_add,mul_assoc]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
