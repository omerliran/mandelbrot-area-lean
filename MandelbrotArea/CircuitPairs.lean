module

public import MandelbrotArea.CircuitVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial tests for the reduced coordinates

Three auxiliary coordinates certify primitivity. The coefficients
in the adjacency equation use the reduced pair (1681,144).
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open OAI.SingleFold

@[expose] public def inverse (a b : ℕ) (w : Fin 3 → ℕ) :=
  a = 1 + w 0 + w 1 ∧ b*w 0 + a = 1 + w 2*a

public lemma inverse_valid {a b w} (h : inverse a b w) :
    RationalCode.Valid ⟨b,0,a,w 0,w 1,w 2⟩ :=
  ⟨mul_zero _,h.1,by simpa using h.2⟩

public lemma inverse_unique (a b : ℕ) (w v : Fin 3 → ℕ) (h : inverse a b w)
    (k : inverse a b v) : w=v := by
  have u := RationalCode.unique (inverse_valid h) (inverse_valid k) rfl
  funext i
  fin_cases i
  · exact congrArg RationalCode.t u
  · exact congrArg RationalCode.s u
  · exact congrArg RationalCode.q u

public lemma inverse_iff (a b : ℕ) : (∃ w, inverse a b w) ↔ Base a b := by
  constructor
  · rintro ⟨w,t⟩
    have r := RationalCode.reduced (inverse_valid t)
    exact ⟨RationalCode.den_pos (inverse_valid t),by simpa using r.symm⟩
  · intro h
    obtain ⟨t,s,q,e,d⟩ := RationalCode.inverse_exists h.1 h.2.symm
    exact ⟨![t,s,q],e,d⟩

namespace Value

variable {α : Type} {a b u v : (α → ℕ) → ℕ}

@[expose] public def base (x : Value a) (y : Value b) : Test (fun z ↦ Base (a z) (b z)) := by
  let w (i : Fin 3) := var (Sum.inr i : α ⊕ Fin 3)
  let l := x.lift (Sum.inl : α → α ⊕ Fin 3)
  let r := y.lift (Sum.inl : α → α ⊕ Fin 3)
  let one := const (α:=α ⊕ Fin 3) 1
  have p := (l.eq ((one.add (w 0)).add (w 1))).and
    (((r.mul (w 0)).add l).eq (one.add ((w 2).mul l)))
  exact (p.hide (fun z ↦ inverse_unique (a z) (b z))).congr (fun z ↦ inverse_iff (a z) (b z))

@[expose] public def minusSquare (x : Value a) (y : Value b) :
    Test (fun z ↦ ∃ t, b z + t*t = a z) := by
  let t := var (Sum.inr 0 : α ⊕ Fin 1)
  have p := ((y.lift Sum.inl).add (t.mul t)).eq (x.lift Sum.inl)
  refine p.one ?_
  intro z h k
  change b z + h*h = a z → b z + k*k = a z → _
  intro t g
  nlinarith

@[expose] public def accept (x : Value a) (y : Value b) :
    Test (fun z ↦ Accept (a z) (b z)) :=
  let t := (const 5).mul y
  (x.base y).and (((const 0).lt y).and
    (x.square.and (y.square.and ((x.minusSquare t).and (x.add t).square))))

@[expose] public def edge (x : Value a) (y : Value b) (r : Value u) (s : Value v) :
    Test (fun z ↦ Edge (a z) (b z) (u z) (v z)) := by
  let f := 144*x.poly
  let g := 1681*y.poly
  let i := 1681*x.poly
  let j := 3600*y.poly
  let t := ((f-g)^2*r.poly^2+(i+j)^2*s.poly^2) - 2*(f+g)*(i-j)*r.poly*s.poly
  refine (Test.zero t).congr ?_
  intro z
  have A := x.atInput z
  have B := y.atInput z
  have U := r.atInput z
  have V := s.atInput z
  unfold evalZ at A B U V ⊢
  simp only [t,f,g,i,j,map_add,map_sub,map_mul,map_pow,map_ofNat,A,B,U,V,sub_eq_zero,Edge]

end Value

end
end MandelbrotArea.Circuit
