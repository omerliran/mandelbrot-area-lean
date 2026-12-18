module

public import MandelbrotArea.PeriodicRoots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Preimages of the critical point and the fixed point kernel
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def lifts (c a : ℂ) : Finset ℂ :=
  {Complex.sqrt (a-c), -Complex.sqrt (a-c)}

public lemma lifted : z ∈ lifts c a ↔ quad c z = a := by
  rw [lifts,Finset.mem_insert,Finset.mem_singleton,← sq_eq_sq_iff_eq_or_eq_neg,
    Complex.sqrt,Complex.cpow_ofNat_inv_pow,quad,eq_sub_iff_add_eq]

@[expose] public def tree (c : ℂ) : ℕ → Finset ℂ
  | 0 => {0}
  | n+1 => (tree c n).biUnion (lifts c)

public lemma at_zero (c z : ℂ) (n : ℕ) : z ∈ tree c n ↔ (quad c)^[n] z = 0 := by
  induction n generalizing z with
  | zero => simp [tree]
  | succ n ih =>
    simp only [tree,Finset.mem_biUnion,lifted,ih,iterate_succ_apply]
    exact ⟨fun ⟨a,m,h⟩ ↦ h.symm ▸ m,fun m ↦ ⟨_,m,rfl⟩⟩

public lemma split_tree (c : ℂ) (n : ℕ) (g : ℂ → ℂ) :
    ∑ x ∈ tree c (n+1), g x = ∑ a ∈ tree c n, ∑ x ∈ lifts c a, g x := by
  rw [tree,Finset.sum_biUnion]
  intro x _ y _ b
  exact Finset.disjoint_left.mpr fun z u v ↦ b ((lifted.mp u).symm.trans (lifted.mp v))

public lemma landing_point (v : a ∈ tree c i) (n : ℕ) :
    (quad c)^[i+(n+1)] a = critical n c := by
  rw [Nat.add_comm,iterate_add_apply,(at_zero c a i).mp v,iterate_succ_apply,critical_eq]
  simp [quad]

public lemma landing_slope (v : a ∈ tree c i) (n : ℕ) :
    mulAt c a (i+(n+1)) = 0 := by
  by_contra d
  exact point_nonzero d i (by omega) ((at_zero c a i).mp v)

public lemma landing_regular (u : ∀ i, critical i c ≠ 0) (v : a ∈ tree c i) (n : ℕ) :
    critical n c ≠ a := by
  intro e
  apply u (i+n)
  rw [critical_eq,iterate_add_apply,← critical_eq,e]
  exact (at_zero _ _ _).mp v

public lemma landing_kernel (u : ∀ i, critical i c ≠ 0) (s : Repelling c)
    (v : a ∈ tree c i) (n : ℕ) :
    ∑ w ∈ fixed c (i+(n+1)), (w-a)⁻¹ = (critical n c-a)⁻¹ := by
  have t : a ∉ fixed c (i+(n+1)) := by
    rw [fixed_iff (by omega),landing_point v]
    exact landing_regular u v n
  rw [fixed_kernel s (by omega) t,landing_slope v,landing_point v,sub_zero,one_div]

end
end MandelbrotArea.Periods.Susceptibility
