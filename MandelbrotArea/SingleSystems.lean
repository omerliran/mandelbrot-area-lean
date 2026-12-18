module

public import MandelbrotArea.SingleRelation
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
# Finite differential systems for sums, products and sines of polynomials
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open Polynomial

namespace Differential
variable {α β : Type} {f g : ℝ → ℝ} {u : α → ℝ → ℝ} {v : β → ℝ → ℝ}

public lemma Combination.product (p : Combination u f) (q : Combination v g) :
    Combination (fun i : α × β ↦ fun t ↦ u i.1 t * v i.2 t) (fun t ↦ f t * g t) := by
  induction p with
  | atom i =>
    induction q with
    | atom j => exact atom (u:=fun k : α × β ↦ fun t ↦ u k.1 t * v k.2 t) (i,j)
    | add _ _ a b => simpa only [mul_add] using a.add b
    | scale r _ a => simpa only [mul_left_comm] using a.scale r
  | add _ _ a b => simpa only [add_mul] using a.add b
  | scale r _ a => simpa only [mul_assoc] using a.scale r

namespace FiniteSystem

public lemma poly (p : ℝ[X]) : FiniteSystem (fun t ↦ p.eval t) := by
  let w : Unit → ℝ → ℝ := fun _ _ ↦ 1
  have a := Combination.atom (u:=w) ()
  refine ⟨Unit,inferInstance,w,fun _ ↦ ⟨differentiable_const _,?_⟩,?_⟩
  · simpa [w] using a.scale 0
  simpa only [w,mul_one] using a.scale p

public lemma add (p : FiniteSystem f) (q : FiniteSystem g) :
    FiniteSystem (fun t ↦ f t + g t) := by
  obtain ⟨α,_,u,a,h⟩ := p
  obtain ⟨β,_,v,b,k⟩ := q
  let w := Sum.elim u v
  have m (i : α) : Combination w (u i) := Combination.atom (u:=w) (.inl i)
  have n (i : β) : Combination w (v i) := Combination.atom (u:=w) (.inr i)
  refine ⟨α ⊕ β,inferInstance,w,?_,(h.map m).add (k.map n)⟩
  rintro (i|i)
  · exact ⟨(a i).1,(a i).2.map m⟩
  exact ⟨(b i).1,(b i).2.map n⟩

public lemma mul (p : FiniteSystem f) (q : FiniteSystem g) :
    FiniteSystem (fun t ↦ f t * g t) := by
  obtain ⟨α,_,u,a,h⟩ := p
  obtain ⟨β,_,v,b,k⟩ := q
  refine ⟨α × β,inferInstance,_,?_,h.product k⟩
  rintro ⟨i,j⟩
  have l (t) := ((a i).1 t).hasDerivAt.fun_mul ((b j).1 t).hasDerivAt
  have e := funext fun t ↦ (l t).deriv
  refine ⟨fun t ↦ (l t).differentiableAt,?_⟩
  rw [e]
  exact ((a i).2.product (.atom j)).add ((Combination.atom i).product (b j).2)

public lemma sine (p : ℝ[X]) : FiniteSystem (fun t ↦ Real.sin (p.eval t)) := by
  let w : Bool → ℝ → ℝ
    | false => fun t ↦ Real.sin (p.eval t)
    | true => fun t ↦ Real.cos (p.eval t)
  have a := Combination.atom (u:=w) false
  have b := Combination.atom (u:=w) true
  refine ⟨Bool,inferInstance,w,?_,a⟩
  rintro (_|_)
  · have h (t) := (p.hasDerivAt t).sin
    refine ⟨fun t ↦ (h t).differentiableAt,?_⟩
    have e : deriv (w false) = fun t ↦ (derivative p).eval t * w true t := by
      funext t
      exact (h t).deriv.trans (mul_comm _ _)
    rw [e]
    exact b.scale _
  have h (t) := (p.hasDerivAt t).cos
  refine ⟨fun t ↦ (h t).differentiableAt,?_⟩
  have e : deriv (w true) = fun t ↦ (-derivative p).eval t * w false t := by
    funext t
    simp only [w,(h t).deriv,eval_neg]
    ring
  rw [e]
  exact a.scale _

end FiniteSystem

end Differential

end
end MandelbrotArea.Sharp
