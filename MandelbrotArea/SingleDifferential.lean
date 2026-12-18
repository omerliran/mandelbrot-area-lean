module

public import MandelbrotArea.SingleSystems
public import MandelbrotArea.SingleValues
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
# The sharp bounds can be taken over D-finite functions
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open Polynomial

namespace Differential
variable {α β : Type} {f g : ℝ → ℝ} {u : α → ℝ → ℝ} {v : β → ℝ → ℝ}

@[expose] public def IsPoly (f : ℝ → ℝ) := ∃ p : ℝ[X], ∀ t, f t = p.eval t

public lemma IsPoly.system (h : IsPoly f) : FiniteSystem f := by
  obtain ⟨p,w⟩ := h
  rw [funext w]
  exact FiniteSystem.poly p

public lemma IsPoly.constant (x : ℝ) : IsPoly (fun _ ↦ x) :=
  ⟨C x,fun _ ↦ (eval_C).symm⟩

public lemma system {k : ℕ} (a : Expr k f) :
    (k = 0 → IsPoly f) ∧ (k ≤ 1 → FiniteSystem f) := by
  induction a with
  | input =>
    have h : IsPoly (fun t ↦ t) := ⟨X,fun _ ↦ eval_X.symm⟩
    exact ⟨fun _ ↦ h,fun _ ↦ h.system⟩
  | nat n => exact ⟨fun _ ↦ .constant _,fun _ ↦ (IsPoly.constant _).system⟩
  | pi => exact ⟨fun _ ↦ .constant _,fun _ ↦ (IsPoly.constant _).system⟩
  | scale _ ih =>
    constructor
    · intro v
      obtain ⟨p,h⟩ := ih.1 v
      exact ⟨p * C (2*π)⁻¹,fun t ↦ by simp only [eval_mul,eval_C,h,div_eq_mul_inv]⟩
    intro v
    simpa only [div_eq_mul_inv] using (ih.2 v).mul (IsPoly.constant (2*π)⁻¹).system
  | add _ _ a b =>
    refine ⟨fun v ↦ ?_,fun v ↦ (a.2 v).add (b.2 v)⟩
    obtain ⟨p,h⟩ := a.1 v
    obtain ⟨q,l⟩ := b.1 v
    exact ⟨p+q,fun t ↦ by simp only [eval_add,h,l]⟩
  | sub _ _ a b =>
    constructor
    · intro v
      obtain ⟨p,h⟩ := a.1 v
      obtain ⟨q,l⟩ := b.1 v
      exact ⟨p-q,fun t ↦ by simp only [eval_sub,h,l]⟩
    intro v
    simpa only [sub_eq_add_neg,mul_neg_one] using
      (a.2 v).add ((b.2 v).mul (IsPoly.constant (-1)).system)
  | mul _ _ a b =>
    refine ⟨fun v ↦ ?_,fun v ↦ (a.2 v).mul (b.2 v)⟩
    obtain ⟨p,h⟩ := a.1 v
    obtain ⟨q,l⟩ := b.1 v
    exact ⟨p*q,fun t ↦ by simp only [eval_mul,h,l]⟩
  | sin _ ih =>
    refine ⟨by omega,fun v ↦ ?_⟩
    obtain ⟨p,h⟩ := ih.1 (by omega)
    rw [funext h]
    exact FiniteSystem.sine p

public theorem equation (a : Expr 1 f) : Equation f :=
  ((system a).2 le_rfl).equation

public theorem values : Equation Single.radial ∧ Equation Single.exterior ∧ Equation Single.both :=
  ⟨equation Single.finite.1,equation Single.finite.2.1,equation Single.finite.2.2⟩

end Differential

end
end MandelbrotArea.Sharp
