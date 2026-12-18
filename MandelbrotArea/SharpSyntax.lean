module

public import MandelbrotArea.SharpDense
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite expression grammar with a prescribed sine nesting depth
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

public inductive Expr : ℕ → (ℝ → ℝ) → Prop
  | input {k} : Expr k (fun x ↦ x)
  | nat {k} (n : ℕ) : Expr k (fun _ ↦ (n:ℝ))
  | pi {k} : Expr k (fun _ ↦ π)
  | scale {k} {f} : Expr k f → Expr k (fun x ↦ f x / (2*π))
  | add {k} {f g} : Expr k f → Expr k g → Expr k (fun x ↦ f x + g x)
  | sub {k} {f g} : Expr k f → Expr k g → Expr k (fun x ↦ f x - g x)
  | mul {k} {f g} : Expr k f → Expr k g → Expr k (fun x ↦ f x * g x)
  | sin {k} {f} : Expr k f → Expr (k+1) (fun x ↦ Real.sin (f x))

namespace Expr
variable {k : ℕ} {f g : ℝ → ℝ}

public lemma zero : Expr k (fun _ ↦ 0) := by simpa using nat (k:=k) 0
public lemma one : Expr k (fun _ ↦ 1) := by simpa using nat (k:=k) 1
public lemma two : Expr k (fun _ ↦ 2) := by simpa using nat (k:=k) 2
public lemma eight : Expr k (fun _ ↦ 8) := by simpa using nat (k:=k) 8
public lemma weight : Expr k (fun _ ↦ 128) := by simpa using nat (k:=k) 128

public lemma pow (p : Expr k f) (n : ℕ) : Expr k (fun x ↦ (f x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ];exact ih.mul p

public lemma promote (p : Expr k f) : Expr (k+1) f := by
  induction p with
  | input => exact input
  | nat n => exact nat n
  | pi => exact pi
  | scale _ ih => exact ih.scale
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | sin _ a => exact a.sin

public lemma wave_one (i : ℕ) : Expr 1 (wave i) :=
  input.mul (input.pow (freq i)).sin

public theorem entire (p : Expr k f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F x = (f x:ℂ) := by
  induction p with
  | input => exact ⟨id,differentiable_id,fun _ ↦ rfl⟩
  | nat n => exact ⟨_,differentiable_const ((n:ℝ):ℂ),fun _ ↦ rfl⟩
  | pi => exact ⟨_,differentiable_const (π:ℂ),fun _ ↦ rfl⟩
  | scale _ ih =>
    obtain ⟨F,a,b⟩ := ih
    exact ⟨_,a.div_const ((2*π:ℝ):ℂ),by intro x;simp only [b,Complex.ofReal_div]⟩
  | add _ _ i j =>
    obtain ⟨F,a,b⟩ := i
    obtain ⟨G,c,d⟩ := j
    exact ⟨fun z ↦ F z + G z,a.add c,by intro x;simp only [b,d,Complex.ofReal_add]⟩
  | sub _ _ i j =>
    obtain ⟨F,a,b⟩ := i
    obtain ⟨G,c,d⟩ := j
    exact ⟨fun z ↦ F z - G z,a.sub c,by intro x;simp only [b,d,Complex.ofReal_sub]⟩
  | mul _ _ i j =>
    obtain ⟨F,a,b⟩ := i
    obtain ⟨G,c,d⟩ := j
    exact ⟨fun z ↦ F z * G z,a.mul c,by intro x;simp only [b,d,Complex.ofReal_mul]⟩
  | sin _ i =>
    obtain ⟨F,a,b⟩ := i
    exact ⟨fun z ↦ Complex.sin (F z),Complex.differentiable_sin.comp a,
      by intro x;simp only [b,Complex.ofReal_sin]⟩

end Expr

end
end MandelbrotArea.Sharp
