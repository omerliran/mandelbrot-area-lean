module

public import MandelbrotArea.PeriodicTree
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
# Propagating a simple pole along the preimage tree
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def residueAt (c : ℂ) (n : ℕ) (a : ℂ) := (2*(mulAt c a n)^2)⁻¹

@[expose] public def potential (c : ℂ) (n : ℕ) (z : ℂ) :=
  ∑ a ∈ tree c n, residueAt c n a * (z-a)⁻¹

public lemma potential_zero (c z : ℂ) : potential c 0 z = (2*z)⁻¹ := by
  simp [potential,tree,residueAt,mulAt,orbit,mul_comm]

public lemma potential_fixed (u : ∀ i, critical i c ≠ 0) (s : Repelling c) (i j : ℕ) :
    ∑ w ∈ fixed c (i+(j+1)), potential c i w = potential c i (critical j c) := by
  unfold potential
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a m ↦ ?_
  rw [← Finset.mul_sum,landing_kernel u s m]

public lemma step_multiplier (c a : ℂ) (n : ℕ) :
    mulAt c a (n+1) = mulAt c (quad c a) n * (2*a) := by
  have t := (state c (quad c a) n).2.comp a (quad_deriv c a)
  rw [← iterate_succ] at t
  exact (state _ _ _).2.unique t

public lemma lift_weight (v : z ∈ lifts c a) (n : ℕ) :
    residueAt c (n+1) z = residueAt c n a * (4*(a-c))⁻¹ := by
  rw [residueAt,residueAt,step_multiplier,lifted.mp v]
  have d := lifted.mp v
  rw [quad] at d
  rw [← mul_inv]
  congr 1
  rw [show a-c = z^2 by rw [← d,add_sub_cancel_right]]
  ring

public lemma lift_kernel (b : a ≠ c) (m : quad c z ≠ a) (h : z ≠ 0) :
    (4*(a-c))⁻¹ * (∑ x ∈ lifts c a, (z-x)⁻¹) =
      ((quad c z-a)⁻¹ - (c-a)⁻¹)/(2*z) := by
  let y := Complex.sqrt (a-c)
  have e : y^2 = a-c := by unfold y; rw [Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  have t := sub_ne_zero.mpr b
  have f := sub_ne_zero.mpr b.symm
  have n : y ≠ -y := by
    intro k
    have v : y = 0 := by linear_combination k/2
    rw [v,zero_pow (by decide : 2 ≠ 0)] at e
    exact t e.symm
  have r := sub_ne_zero.mpr m
  have v : z-y ≠ 0 := sub_ne_zero.mpr fun l ↦ m (by rw [l,quad,e,sub_add_cancel])
  have w : z+y ≠ 0 := by
    intro k
    apply m
    rw [eq_neg_of_add_eq_zero_left k,quad,neg_sq,e,sub_add_cancel]
  change _ * (∑ x ∈ ({y,-y} : Finset ℂ), (z-x)⁻¹) = _
  rw [Finset.sum_pair n,sub_neg_eq_add]
  field_simp
  rw [quad]
  linear_combination (4*z^2*(c-a)) * e

public lemma potential_step (u : ∀ i, critical i c ≠ 0) (b : z ≠ 0)
    (v : (quad c)^[n+1] z ≠ 0) :
    potential c (n+1) z = (potential c n (quad c z)-potential c n c)/(2*z) := by
  rw [potential,split_tree,potential,potential,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a k
  have p : a ≠ c := (landing_regular u k 0).symm
  have q : quad c z ≠ a := by
    intro e
    rw [iterate_succ_apply,e,(at_zero _ _ _).mp k] at v
    exact v rfl
  rw [← mul_sub, mul_div_assoc,← lift_kernel p q b,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x e
  rw [lift_weight e]

end
end MandelbrotArea.Periods.Susceptibility
