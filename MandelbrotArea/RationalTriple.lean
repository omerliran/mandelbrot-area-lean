module

public import MandelbrotArea.MultiplierDiagonal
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
Rational expressions over the algebraic integers

All denominators in the grammar are required to be nonzero at
the origin. Each of the two formulas for any first-return center
satisfies this finite grammar.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Periods
open scoped ComplexConjugate

public inductive IsRat : Triple → Prop
  | const {c : ℂ} (h : IsIntegral ℤ c) : IsRat fun _ _ _ ↦ c
  | Z : IsRat fun z _ _ ↦ z
  | S : IsRat fun _ s _ ↦ s
  | W : IsRat fun _ _ w ↦ w
  | add {f g : Triple} (a : IsRat f) (b : IsRat g) :
      IsRat fun z s w ↦ f z s w+g z s w
  | sub {f g : Triple} (a : IsRat f) (b : IsRat g) :
      IsRat fun z s w ↦ f z s w-g z s w
  | mul {f g : Triple} (a : IsRat f) (b : IsRat g) :
      IsRat fun z s w ↦ f z s w*g z s w
  | div {f g : Triple} (a : IsRat f) (b : IsRat g) (h : g 0 0 0 ≠ 0) :
      IsRat fun z s w ↦ f z s w/g z s w

@[expose] public def reflect (F : Triple) (z s w : ℂ) :=
  conj (F (conj z) (conj s) (conj w))

@[expose] public def pack (F : Triple) (p : ℂ × ℂ) := F p.1 p.2

public lemma IsRat.analytic {F : Triple} (h : IsRat F) :
    AnalyticAt ℂ (uncurry (pack F)) ((0,0),0) := by
  induction h with
  | const _ => exact analyticAt_const
  | Z => exact analyticAt_fst.comp analyticAt_fst
  | S => exact analyticAt_snd.comp analyticAt_fst
  | W => exact analyticAt_snd
  | add _ _ i j => exact i.fun_add j
  | sub _ _ i j => exact i.fun_sub j
  | mul _ _ i j => exact i.fun_mul j
  | div _ _ v i j => exact i.fun_div j v

public lemma IsRat.reflection {F : Triple} (h : IsRat F) : IsRat (reflect F) := by
  unfold reflect
  induction h with
  | const a => exact .const (a.map (starRingEnd ℂ).toIntAlgHom)
  | Z => simpa only [starRingEnd_self_apply] using Z
  | S => simpa only [starRingEnd_self_apply] using S
  | W => simpa only [starRingEnd_self_apply] using W
  | add _ _ i j => simp only [map_add]; exact .add i j
  | sub _ _ i j => simp only [map_sub]; exact .sub i j
  | mul _ _ i j => simp only [map_mul]; exact .mul i j
  | div _ _ v i j =>
    simp only [map_div₀]
    exact .div i j (by simpa using v)

public lemma Poly.rational {A : Plane} (h : Poly A) {X Y : Triple}
    (x : IsRat X) (y : IsRat Y) : IsRat (fun z s w ↦ A (X z s w) (Y z s w)) := by
  induction h with
  | const e => exact .const e
  | X => exact x
  | Y => exact y
  | add _ _ i j => exact .add i j
  | sub _ _ i j => exact .sub i j
  | mul _ _ i j => exact .mul i j

public lemma rational {C A D Φ : Plane} (h : Poly C) (a : Poly A)
    (d : Poly D) (u : D 0 0 ≠ 0) (b : Poly Φ) (v : Φ 0 0 ≠ 0) :
    IsRat (resolvent C A D Φ) := by
  have x := IsRat.Z.mul .S
  exact (a.rational x .Z).div (((h.normal.rational .Z .S).mul (d.rational x .Z)).mul
    ((b.rational x .Z).sub .W)) (by simp [normal,u,v])

public theorem both_rational (a : ↑centers) :
    IsRat (derivativeAt a) ∧ IsRat (valueAt a) := by
  have e := index_spec a
  obtain ⟨h,b⟩ := Orbit.polynomials e.1
  have v := Orbit.nonzero e.1 e.2
  exact ⟨rational h h.pivot Poly.one one_ne_zero b v,
    rational h (h.jacobian b) b v b v⟩

end
end MandelbrotArea.Diagonal
