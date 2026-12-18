module

public import MandelbrotArea.SingleSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A scalar polynomial differential equation from a finite system
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open Polynomial

namespace Differential
variable {α β : Type} {f g : ℝ → ℝ} {u : α → ℝ → ℝ} {v : β → ℝ → ℝ}

@[expose] public def Equation (f : ℝ → ℝ) :=
  ∃ (n : ℕ) (p : ℕ → ℝ[X]), (∃ i < n, p i ≠ 0) ∧
    ∀ t, ∑ i ∈ Finset.range n, (p i).eval t * iteratedDeriv i f t = 0

variable [Fintype α]

public lemma dependence (V : ℕ → α → ℝ[X]) :
    ∃ (n : ℕ) (p : ℕ → ℝ[X]), (∃ i < n, p i ≠ 0) ∧
      ∀ j, ∑ i ∈ Finset.range n, p i * V i j = 0 := by
  let n := Fintype.card α + 1
  have b : ¬LinearIndependent ℝ[X] (fun i : Fin n ↦ V i.val) := by
    intro h
    have u := h.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_pi] at u
    exact (Nat.lt_succ_self (Fintype.card α)).not_ge u
  obtain ⟨a,l,i,r⟩ := Fintype.not_linearIndependent_iff.mp b
  let p := fun j ↦ if h : j < n then a ⟨j,h⟩ else 0
  refine ⟨n,p,⟨i.val,i.isLt,?_⟩,?_⟩
  · simpa [p,i.isLt] using r
  intro j
  have h := congrFun l j
  rw [Finset.sum_apply] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ p i * V i j)]
  simpa [p,Pi.smul_apply,smul_eq_mul] using h

omit [Fintype α] in
public theorem FiniteSystem.equation (h : FiniteSystem f) : Equation f := by
  obtain ⟨α,a,u,b,w⟩ := h
  choose V e using fun n ↦ (w.all b n).coefficients
  obtain ⟨n,p,r,k⟩ := dependence V
  refine ⟨n,p,r,fun t ↦ ?_⟩
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have s := congrArg (Polynomial.eval t) (k j)
  rw [eval_finsetSum,eval_zero] at s
  simp only [eval_mul] at s
  simp only [← mul_assoc,← Finset.sum_mul,s,zero_mul]

end Differential

end
end MandelbrotArea.Sharp
