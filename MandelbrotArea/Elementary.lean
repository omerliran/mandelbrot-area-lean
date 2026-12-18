module

public import MandelbrotArea.NaturalFormula
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Continuous elementary functions on the line

Only rational constants and π are available. We require positive
denominators and positive logarithm arguments everywhere. The inverse
sine occurs only in the combination arcsin(sin(x)).
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

public inductive Elementary : (ℝ → ℝ) → Prop
  | input : Elementary (fun x ↦ x)
  | one : Elementary (fun _ ↦ 1)
  | pi : Elementary (fun _ ↦ π)
  | add {f g} : Elementary f → Elementary g → Elementary (fun x ↦ f x + g x)
  | sub {f g} : Elementary f → Elementary g → Elementary (fun x ↦ f x - g x)
  | mul {f g} : Elementary f → Elementary g → Elementary (fun x ↦ f x * g x)
  | div {f g} : Elementary f → Elementary g → (∀ x, 0 < g x) → Elementary (fun x ↦ f x / g x)
  | abs {f} : Elementary f → Elementary (fun x ↦ |f x|)
  | log {f} : Elementary f → (∀ x, 0 < f x) → Elementary (fun x ↦ Real.log (f x))
  | exp {f} : Elementary f → Elementary (fun x ↦ Real.exp (f x))
  | wave {f} : Elementary f → Elementary (fun x ↦ Real.arcsin (Real.sin (f x)))

namespace Elementary

variable {f g : ℝ → ℝ}

public theorem continuous (p : Elementary f) : Continuous f := by
  induction p with
  | input => exact continuous_id'
  | one | pi => exact continuous_const
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | div _ _ p h k => exact h.div₀ k (fun x ↦ (p x).ne')
  | abs _ h => exact h.abs
  | log _ p h => exact h.log (fun x ↦ (p x).ne')
  | exp _ h => exact h.rexp
  | wave _ h => exact (Real.continuous_sin.comp h).arcsin

public lemma congr (h : Elementary f) (e : ∀ x, f x = g x) : Elementary g := funext e ▸ h

public lemma comp (h : Elementary f) (k : Elementary g) : Elementary (fun x ↦ f (g x)) := by
  induction h with
  | input => exact k
  | one => exact .one
  | pi => exact .pi
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j
  | div _ _ p i j => exact i.div j (fun x ↦ p _)
  | abs _ i => exact i.abs
  | log _ p i => exact i.log (fun x ↦ p _)
  | exp _ i => exact i.exp
  | wave _ i => exact i.wave

public lemma zero : Elementary (fun _ ↦ 0) := (one.sub one).congr (fun _ ↦ sub_self _)
public lemma two : Elementary (fun _ ↦ 2) := (one.add one).congr (fun _ ↦ by norm_num)
public lemma four : Elementary (fun _ ↦ 4) := (two.add two).congr (fun _ ↦ by norm_num)
public lemma half : Elementary (fun _ ↦ 1/2) := one.div two (by intro; norm_num)

public lemma nat (n : ℕ) : Elementary (fun _ ↦ (n:ℝ)) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa using ih.add one

public lemma sup (h : Elementary f) (k : Elementary g) :
    Elementary (fun x ↦ max (f x) (g x)) := by
  apply (((h.add k).add (h.sub k).abs).div two (fun _ ↦ by norm_num)).congr
  intro x
  rcases le_total (f x) (g x) with e|e
  · rw [max_eq_right e,abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  · rw [max_eq_left e,abs_of_nonneg (sub_nonneg.mpr e)]
    ring

public lemma inf (h : Elementary f) (k : Elementary g) :
    Elementary (fun x ↦ min (f x) (g x)) := by
  apply ((h.add k).sub (h.sup k)).congr
  intro x
  rcases le_total (f x) (g x) with e|e
  · rw [max_eq_right e,min_eq_left e,add_sub_cancel_right]
  · rw [max_eq_left e,min_eq_right e,add_sub_cancel_left]

end Elementary

end
end MandelbrotArea.ArithmeticTerm
