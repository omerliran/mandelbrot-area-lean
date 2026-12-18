module

public import MandelbrotArea.DiagonalFactor
public import MandelbrotArea.CenterJacobian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
Polynomials in the two local coordinates

Track coefficients in the algebraic integers. The operations here
are just ring operations, substitution and partial differentiation.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

public abbrev Plane := ℂ → ℂ → ℂ

public inductive Poly : Plane → Prop
  | const {c : ℂ} (h : IsIntegral ℤ c) : Poly (fun _ _ ↦ c)
  | X : Poly fun x _ ↦ x
  | Y : Poly fun _ y ↦ y
  | add {f g : Plane} (a : Poly f) (b : Poly g) : Poly fun x y ↦ f x y+g x y
  | sub {f g : Plane} (a : Poly f) (b : Poly g) : Poly fun x y ↦ f x y-g x y
  | mul {f g : Plane} (a : Poly f) (b : Poly g) : Poly fun x y ↦ f x y*g x y

@[expose] public def dx (f : Plane) (x y : ℂ) := deriv (fun u ↦ f u y) x
@[expose] public def dy (f : Plane) (x y : ℂ) := deriv (f x) y

namespace Poly
variable {f g : Plane} {x y : ℂ} {τ : ℂ → ℂ}

public lemma zero : Poly (fun _ _ ↦ 0) := const isIntegral_zero
public lemma one : Poly (fun _ _ ↦ 1) := const isIntegral_one
public lemma two : Poly (fun _ _ ↦ 2) := by
  simpa only [one_add_one_eq_two] using one.add one

public lemma pow (a : Poly f) (n : ℕ) : Poly fun x y ↦ (f x y)^n := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n h => simpa only [pow_succ] using h.mul a

public lemma subst {u v : Plane} (a : Poly f) (l : Poly u) (r : Poly v) :
    Poly (fun x y ↦ f (u x y) (v x y)) := by
  induction a with
  | const h => exact const h
  | X => exact l
  | Y => exact r
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j

public lemma analytic (a : Poly f) (x y : ℂ) : AnalyticAt ℂ (uncurry f) (x,y) := by
  induction a with
  | const _ => exact analyticAt_const
  | X => exact analyticAt_fst
  | Y => exact analyticAt_snd
  | add _ _ i j => exact i.fun_add j
  | sub _ _ i j => exact i.fun_sub j
  | mul _ _ i j => exact i.fun_mul j

public lemma along (a : Poly f) (t : AnalyticAt ℂ τ x) :
    AnalyticAt ℂ (fun x ↦ f x (τ x)) x :=
  (a.analytic x (τ x)).comp_of_eq (analyticAt_id.prod t) rfl

public lemma first (a : Poly f) (x y : ℂ) :
    HasDerivAt (fun z ↦ f z y) (dx f x y) x :=
  ((a.analytic x y).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.hasDerivAt

public lemma second (a : Poly f) (x y : ℂ) :
    HasDerivAt (f x) (dy f x y) y :=
  ((a.analytic x y).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt

public lemma partials (a : Poly f) : Poly (dx f) ∧ Poly (dy f) := by
  induction a with
  | const h =>
    unfold dx dy
    simp only [deriv_const']
    exact ⟨zero,zero⟩
  | X =>
    unfold dx dy
    simp only [deriv_const',deriv_id'']
    exact ⟨one,zero⟩
  | Y =>
    unfold dx dy
    simp only [deriv_const',deriv_id'']
    exact ⟨zero,one⟩
  | @add f g a b i j =>
    have x : dx (fun x y ↦ f x y+g x y) = fun x y ↦ dx f x y+dx g x y :=
      funext fun x ↦ funext fun y ↦ ((a.first x y).fun_add (b.first x y)).deriv
    have y : dy (fun x y ↦ f x y+g x y) = fun x y ↦ dy f x y+dy g x y :=
      funext fun x ↦ funext fun y ↦ ((a.second x y).fun_add (b.second x y)).deriv
    rw [x,y]
    exact ⟨i.1.add j.1,i.2.add j.2⟩
  | @sub f g a b i j =>
    have x : dx (fun x y ↦ f x y-g x y) = fun x y ↦ dx f x y-dx g x y :=
      funext fun x ↦ funext fun y ↦ ((a.first x y).fun_sub (b.first x y)).deriv
    have y : dy (fun x y ↦ f x y-g x y) = fun x y ↦ dy f x y-dy g x y :=
      funext fun x ↦ funext fun y ↦ ((a.second x y).fun_sub (b.second x y)).deriv
    rw [x,y]
    exact ⟨i.1.sub j.1,i.2.sub j.2⟩
  | @mul f g a b i j =>
    have x : dx (fun x y ↦ f x y*g x y) = fun x y ↦ dx f x y*g x y+f x y*dx g x y :=
      funext fun x ↦ funext fun y ↦ ((a.first x y).fun_mul (b.first x y)).deriv
    have y : dy (fun x y ↦ f x y*g x y) = fun x y ↦ dy f x y*g x y+f x y*dy g x y :=
      funext fun x ↦ funext fun y ↦ ((a.second x y).fun_mul (b.second x y)).deriv
    rw [x,y]
    exact ⟨(i.1.mul b).add (a.mul j.1),(i.2.mul b).add (a.mul j.2)⟩

end Poly

end
end MandelbrotArea.Diagonal
