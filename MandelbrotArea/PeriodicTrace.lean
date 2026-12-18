module

public import MandelbrotArea.PeriodicResolvent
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The critical orbit trace is a sum of reciprocal multipliers

The diagonal convolution below accounts for the full logarithmic
derivative. Fixed points of lower exact period are included.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def cycleTrace (c : ℂ) (n : ℕ) :=
  ∑ w ∈ fixed c n, (mulAt c w n)⁻¹

public theorem diagonal (s : Repelling c) (n : ℕ) :
    cycleTrace c (n+1) = ∑ i ∈ Finset.range (n+1),
      (dyn c (n-i))⁻¹ * potential c i (critical (n-i) c) := by
  have p := nonreturn s
  have t : cycleTrace c (n+1) = ∑ w ∈ fixed c (n+1),
      ∑ i ∈ Finset.range (n+1), (dyn c (n-i))⁻¹ * potential c i w :=
    Finset.sum_congr rfl fun w m ↦ (resolvent p (safe_point s m)).symm
  rw [t, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i m
  have h := Finset.mem_range.mp m
  have d := potential_fixed p s i (n-i)
  rw [show i+(n-i+1)=n+1 by omega] at d
  rw [← Finset.mul_sum,d]

public lemma triangle_sum {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → ℕ → A) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (k+1), F (n-k) i (k-i)) =
    ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-j+1), F (n-j-i) i j := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ ↦ ⟨x.1-x.2,x.2⟩) (fun x _ ↦ ⟨x.2+x.1,x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,i⟩ m
    simp only [Finset.mem_sigma,Finset.mem_range] at *
    omega
  · rintro ⟨j,i⟩ m
    simp only [Finset.mem_sigma,Finset.mem_range] at *
    omega
  · rintro ⟨k,i⟩ m
    simp only [Finset.mem_sigma,Finset.mem_range] at m
    exact congrArg (fun a ↦ Sigma.mk (β:=fun _ : ℕ ↦ ℕ) a i) (show i+(k-i)=k by omega)
  · rintro ⟨j,i⟩ _
    simp
  · rintro ⟨k,i⟩ m
    simp only [Finset.mem_sigma,Finset.mem_range] at m
    dsimp
    rw [show n-(k-i)-i=n-k by omega]

public theorem cycle_convolution (s : Repelling c) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), cycleTrace c (k+1) * (dyn c (n-k))⁻¹) =
      (n+1:ℂ) * (dyn c (n+1))⁻¹ := by
  let F i j k := (dyn c i)⁻¹ * ((dyn c k)⁻¹ * potential c j (critical k c))
  have e := triangle_sum F n
  have t : ∀ k : ℕ, cycleTrace c (k+1) * (dyn c (n-k))⁻¹ =
      ∑ i ∈ Finset.range (k+1), F (n-k) i (k-i) := by
    intro k
    rw [mul_comm,diagonal s,Finset.mul_sum]
  simp_rw [t]
  rw [e]
  have d (j) (m : j ∈ Finset.range (n+1)) :
      (∑ i ∈ Finset.range (n-j+1), F (n-j-i) i j) = (dyn c (n+1))⁻¹ := by
    unfold F
    rw [along_critical (nonreturn s),Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp m))]
  rw [Finset.sum_congr rfl d,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

public theorem periodic_trace (s : Repelling c) (n : ℕ) : trace (n+1) c = cycleTrace c (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have b := cycle_convolution s n
    have v := convolve (n+1) c
    rw [Finset.sum_range_succ,Nat.sub_self,show dyn c 0 = 1 from rfl,inv_one,mul_one] at b
    rw [Nat.cast_succ,Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,
      show dyn c 0 = 1 from rfl,inv_one,mul_one] at v
    have e := Finset.sum_congr (s₁:=Finset.range n) rfl
      (fun i m ↦ congrArg (· * (dyn c (n-i))⁻¹) (ih i (Finset.mem_range.mp m)))
    rw [e] at v
    exact add_left_cancel (v.symm.trans b.symm)

end
end MandelbrotArea.Periods.Susceptibility
