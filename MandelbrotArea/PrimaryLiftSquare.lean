module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.PrimaryMotionZero
import MandelbrotArea.WindowTransferLiftPaths
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

/-!
# A square lift with fixed endpoint values

Restrict the second coordinate to the open set where the initial
root is nonzero. This keeps every noncritical endpoint in the covering
problem. On the other rows the root is zero, and continuity follows
from the norm of its square.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {γ : C(I,ℂ)}

/-- A continuous square root of a constant is fixed by its starting value. -/
private lemma root_fixed {b : ℂ} {h : I → ℂ} (p : Continuous h) (l : h 0 = b)
    (k : ∀ u, h u ^ 2 = b ^ 2) (u : I) : h u = b := by
  by_cases z : b = 0
  · simpa [z] using k u
  have ne (v : I) : h v ≠ 0 := fun e ↦ (pow_ne_zero 2 z) ((k v).symm.trans (by simp [e]))
  exact (Carry.square_constant p ne (fun v w ↦ (k v).trans (k w).symm) u 0).trans l

/-- A marked homotopy lifts from the given initial path through squaring,
also when one or both endpoints lie over the critical value. -/
public theorem boundary_lift (F : I × I → ℂ) (t : Continuous F)
    (s : ∀ u, F (0,u) = γ u ^ 2)
    (i : ∀ u, F (u,0) = γ 0 ^ 2) (j : ∀ u, F (u,1) = γ 1 ^ 2)
    (q : ∀ z : I × I, z.2 ≠ 0 → z.2 ≠ 1 → F z ≠ 0) :
    ∃ H : I × I → ℂ, Continuous H ∧ (∀ z, H z ^ 2 = F z) ∧
      (∀ u, H (0,u) = γ u) ∧ (∀ u, H (u,0) = γ 0) ∧ (∀ u, H (u,1) = γ 1) := by
  have fixed (z : I × I) : F z = 0 ↔ γ z.2 = 0 := by
    obtain ⟨u,v⟩ := z
    by_cases a : v = 0
    · simp [a,i]
    by_cases b : v = 1
    · simp [b,j]
    have ne : γ v ≠ 0 := fun e ↦ q (0,v) a b (by simp [s,e])
    exact iff_of_false (q (u,v) a b) ne
  obtain ⟨H,c,k,l⟩ := lift_fixed_zeros F t γ s fixed
  have edge (v : I) (h : ∀ u, F (u,v) = γ v ^ 2) (u : I) : H (u,v) = γ v :=
    root_fixed (h:=fun w ↦ H (w,v)) (c.comp (continuous_id'.prodMk continuous_const))
      (l v) (fun w ↦ (k (w,v)).trans (h w)) u
  exact ⟨H,c,k,l,edge 0 i,edge 1 j⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
