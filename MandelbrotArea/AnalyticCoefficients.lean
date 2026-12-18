module

public import MandelbrotArea.PlanePolynomial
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

/-!
Divided differences in one variable with analytic parameters

The coefficients only need to be analytic at the origin. This
permits substitution of a local implicit branch before division.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

public inductive PolyY : Plane → Prop
  | base {f : ℂ → ℂ} (a : AnalyticAt ℂ f 0) : PolyY fun x _ ↦ f x
  | Y : PolyY fun _ y ↦ y
  | add {f g : Plane} (a : PolyY f) (b : PolyY g) : PolyY fun x y ↦ f x y+g x y
  | sub {f g : Plane} (a : PolyY f) (b : PolyY g) : PolyY fun x y ↦ f x y-g x y
  | mul {f g : Plane} (a : PolyY f) (b : PolyY g) : PolyY fun x y ↦ f x y*g x y

variable {f g : Plane} {τ : ℂ → ℂ}

public theorem Poly.in_y (h : Poly f) : PolyY f := by
  induction h with
  | const _ => exact .base analyticAt_const
  | X => exact .base analyticAt_id
  | Y => exact .Y
  | add _ _ i j => exact .add i j
  | sub _ _ i j => exact .sub i j
  | mul _ _ i j => exact .mul i j

namespace PolyY

public lemma analytic (h : PolyY f) (z : ℂ) : AnalyticAt ℂ (uncurry f) (0,z) := by
  induction h with
  | base a => exact a.comp_of_eq analyticAt_fst rfl
  | Y => exact analyticAt_snd
  | add _ _ i j => exact i.fun_add j
  | sub _ _ i j => exact i.fun_sub j
  | mul _ _ i j => exact i.fun_mul j

public lemma slice (h : PolyY f) (x z : ℂ) : AnalyticAt ℂ (f x) z := by
  induction h with
  | base _ => exact analyticAt_const
  | Y => exact analyticAt_id
  | add _ _ i j => exact i.fun_add j
  | sub _ _ i j => exact i.fun_sub j
  | mul _ _ i j => exact i.fun_mul j

public lemma along (h : PolyY f) (a : AnalyticAt ℂ τ 0) :
    AnalyticAt ℂ (fun x ↦ f x (τ x)) 0 :=
  (h.analytic _).comp_of_eq (analyticAt_id.prod a) rfl

public theorem split (h : PolyY f) (a : AnalyticAt ℂ τ 0) :
    ∃ L, PolyY L ∧ ∀ x y, f x y - f x (τ x) = (y-τ x) * L x y := by
  induction h with
  | base b =>
    exact ⟨fun _ _ ↦ 0,.base analyticAt_const,fun _ _ ↦ by simp⟩
  | Y =>
    exact ⟨fun _ _ ↦ 1,.base analyticAt_const,fun _ _ ↦ by simp⟩
  | add _ _ i j =>
    obtain ⟨L,p,t⟩ := i
    obtain ⟨G,q,v⟩ := j
    refine ⟨_,p.add q,fun x y ↦ ?_⟩
    rw [mul_add,← t,← v]
    ring
  | sub _ _ i j =>
    obtain ⟨L,p,t⟩ := i
    obtain ⟨G,q,v⟩ := j
    refine ⟨_,p.sub q,fun x y ↦ ?_⟩
    rw [mul_sub,← t,← v]
    ring
  | mul b c i j =>
    obtain ⟨L,p,t⟩ := i
    obtain ⟨G,q,v⟩ := j
    refine ⟨_,(p.mul c).add ((base (b.along a)).mul q),fun x y ↦ ?_⟩
    rw [mul_add,← mul_assoc,← t,mul_left_comm (y-τ x),← v]
    ring

public theorem at_branch (h : PolyY f) (b : PolyY g)
    (e : ∀ x y, f x y - f x (τ x) = (y-τ x)*g x y) (x : ℂ) :
    g x (τ x) = dy f x (τ x) := by
  have p := (h.slice x (τ x)).differentiableAt.hasDerivAt.sub_const (f x (τ x))
  have t := ((hasDerivAt_id' (τ x)).sub_const (τ x)).fun_mul
    (b.slice x (τ x)).differentiableAt.hasDerivAt
  have r := t.unique (p.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (e x y).symm))
  rwa [sub_self,zero_mul,add_zero,one_mul] at r

end PolyY

end
end MandelbrotArea.Diagonal
