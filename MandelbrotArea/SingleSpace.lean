module

public import MandelbrotArea.SharpSyntax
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
# Finite systems of linear differential equations with polynomial coefficients
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open Polynomial

namespace Differential
variable {α β : Type} {f g : ℝ → ℝ} {u : α → ℝ → ℝ} {v : β → ℝ → ℝ}

/-- Polynomial linear combinations of a fixed family of functions. -/
public inductive Combination (u : α → ℝ → ℝ) : (ℝ → ℝ) → Prop
  | atom (i : α) : Combination u (u i)
  | add {f g : ℝ → ℝ} : Combination u f → Combination u g → Combination u (fun t ↦ f t + g t)
  | scale (p : ℝ[X]) {f : ℝ → ℝ} : Combination u f → Combination u (fun t ↦ p.eval t * f t)

@[expose] public def Closed (u : α → ℝ → ℝ) :=
  ∀ i, Differentiable ℝ (u i) ∧ Combination u (deriv (u i))

@[expose] public def FiniteSystem (f : ℝ → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (u : α → ℝ → ℝ), Closed u ∧ Combination u f

namespace Combination

public lemma scalar (a : Combination u f) (r : ℝ) :
    Combination u (fun t ↦ r*f t) := by
  simpa only [eval_C] using scale (C r) a

public lemma map (a : Combination u f) (b : ∀ i, Combination v (u i)) :
    Combination v f := by
  induction a with
  | atom i => exact b i
  | add _ _ p q => exact p.add q
  | scale r _ p => exact p.scale r

public lemma step (a : Combination u f) (b : Closed u) :
    Differentiable ℝ f ∧ Combination u (deriv f) := by
  induction a with
  | atom i => exact b i
  | @add f g _ _ p q =>
    have h : deriv (fun t ↦ f t + g t) = fun t ↦ deriv f t + deriv g t := by
      funext t
      exact ((p.1 t).hasDerivAt.add (q.1 t).hasDerivAt).deriv
    exact ⟨p.1.add q.1,h.symm ▸ p.2.add q.2⟩
  | @scale r f a p =>
    have j (t) := (r.hasDerivAt t).fun_mul (p.1 t).hasDerivAt
    refine ⟨fun t ↦ (j t).differentiableAt,?_⟩
    have h := funext (fun t ↦ (j t).deriv)
    rw [h]
    exact (scale (derivative r) a).add (scale r p.2)

public lemma all (a : Combination u f) (b : Closed u) (n : ℕ) :
    Combination u (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using a
  | succ n ih => rw [iteratedDeriv_succ];exact (ih.step b).2

public lemma coefficients [Fintype α] (a : Combination u f) :
    ∃ p : α → ℝ[X], ∀ t, f t = ∑ i, (p i).eval t * u i t := by
  classical
  induction a with
  | atom i =>
    refine ⟨fun j ↦ if i = j then 1 else 0,fun t ↦ ?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [Ne.symm h]
    simp
  | add _ _ p q =>
    obtain ⟨p,a⟩ := p
    obtain ⟨q,b⟩ := q
    exact ⟨fun i ↦ p i + q i,fun t ↦ by simp only [a,b,eval_add,add_mul,Finset.sum_add_distrib]⟩
  | scale r _ h =>
    obtain ⟨p,a⟩ := h
    exact ⟨fun i ↦ r * p i,fun t ↦ by simp only [a,eval_mul,mul_assoc,Finset.mul_sum]⟩

end Combination

end Differential

end
end MandelbrotArea.Sharp
