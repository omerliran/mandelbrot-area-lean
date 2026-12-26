module

public import MandelbrotArea.StripCollarBasic
import Mathlib.Algebra.Field.Periodic

/-!
# Translating a point into a single period of a strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {p : ℝ} {V : Set ℂ}

public theorem Repeats.int (a : Repeats p V) (z : ℂ) (n : ℤ) :
    z ∈ V ↔ z + (n:ℂ)*(p:ℂ) ∈ V := by
  have h : Periodic (fun w => w ∈ V) (p:ℂ) := fun w => propext (a w).symm
  exact Iff.of_eq (h.int_mul n z).symm

public theorem reduce_point (h : 0 < p) (z : ℂ) :
    ∃ n : ℤ, ∃ t ∈ Icc (0:ℝ) p, z + (n:ℂ)*(p:ℂ) = (t:ℂ) + z.im * Complex.I := by
  obtain ⟨n,i,_⟩ := existsUnique_add_zsmul_mem_Ico h z.re 0
  rw [zero_add,zsmul_eq_mul] at i
  refine ⟨n,_,Ico_subset_Icc_self i,?_⟩
  apply Complex.ext <;> simp

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
