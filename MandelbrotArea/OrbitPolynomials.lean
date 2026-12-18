module

public import MandelbrotArea.InverseDiagonals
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
Two plane polynomials from a finite critical orbit

Put c=a+x and mark the periodic point as x(A+z), where A is the
parameter derivative of the critical return at the center. Divide
both equations by x before setting x to zero. This keeps all
coefficients integral over the integers.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Periods

namespace Orbit

variable {a : ℂ} {n : ℕ}

@[expose] public def remainder (a A : ℂ) : ℕ → Plane
  | 0 => fun _ z ↦ (A+z)^2
  | j+1 => fun x z ↦ 2*critical j a*remainder a A j x z +
      (deriv (critical j) a + x*remainder a A j x z)^2

@[expose] public def position (a A : ℂ) (j : ℕ) (x z : ℂ) :=
  critical j a+x*(deriv (critical j) a+x*remainder a A j x z)

@[expose] public def multiplier (a A : ℂ) : ℕ → Plane
  | 0 => fun _ z ↦ 2*(A+z)
  | j+1 => fun x z ↦ 2 * position a A j x z * multiplier a A j x z

public lemma position_eq (a A : ℂ) (j : ℕ) (x z : ℂ) :
    (orbit (a+x) (x*(A+z)) (j+1)).1 = position a A j x z := by
  induction j with
  | zero =>
    simp [position,critical,orbit,remainder,quad]
    ring
  | succ j ih =>
    rw [orbit]
    change (orbit _ _ (j+1)).1 ^ 2 + (a+x) = _
    rw [ih,position,position,remainder,param_succ,critical]
    ring

public lemma multiplier_eq (a A : ℂ) (j : ℕ) (x z : ℂ) :
    (orbit (a+x) (x*(A+z)) (j+1)).2 = x * multiplier a A j x z := by
  induction j with
  | zero =>
    simp [multiplier,orbit]
    ring
  | succ j ih =>
    rw [orbit]
    change 2*(orbit _ _ (j+1)).1*(orbit _ _ (j+1)).2 = _
    rw [ih,position_eq,multiplier]
    ring

public lemma at_zero (a A : ℂ) (j : ℕ) :
    multiplier a A j 0 0 = 2 * dyn a j * A := by
  induction j with
  | zero => simp [multiplier,dyn,orbit]
  | succ j ih =>
    simp only [multiplier,ih,dyn_succ]
    simp only [position,zero_mul,add_zero]
    ring

public lemma integral (h : IsIntegral ℤ a) {A : ℂ} (t : IsIntegral ℤ A) (j : ℕ) :
    Poly (remainder a A j) ∧ Poly (multiplier a A j) := by
  induction j with
  | zero =>
    rw [remainder,multiplier]
    exact ⟨((Poly.const t).add .Y).pow 2,Poly.two.mul ((Poly.const t).add .Y)⟩
  | succ j ih =>
    have p := Poly.const (integral_values h j).1
    have q := Poly.const (integral_values h j).2
    have w := q.add (Poly.X.mul ih.1)
    have u : Poly (position a A j) := p.add (Poly.X.mul w)
    rw [remainder,multiplier]
    exact ⟨((Poly.two.mul p).mul ih.1).add (w.pow 2),(Poly.two.mul u).mul ih.2⟩

@[expose] public def C (a : ℂ) (n : ℕ) := remainder a (deriv (critical n) a) n
@[expose] public def Φ (a : ℂ) (n : ℕ) := multiplier a (deriv (critical n) a) n

public theorem polynomials (h : critical n a = 0) : Poly (C a n) ∧ Poly (Φ a n) :=
  integral (center_integral h) (integral_values (center_integral h) n).2 n

public lemma nonzero (h : critical n a = 0) (t : ∀ i < n, critical i a ≠ 0) :
    Φ a n 0 0 ≠ 0 := by
  rw [Φ,at_zero]
  exact centerDerivative_ne h t

public theorem equations (h : critical n a = 0) (x z : ℂ) :
    cycleSystem n (a+x,x*(deriv (critical n) a+z)) =
      (x*(x*C a n x z-z),x*Φ a n x z) := by
  simp only [cycleSystem,position_eq,multiplier_eq,position,C,Φ,h]
  congr 1
  ring

end Orbit

end
end MandelbrotArea.Diagonal
