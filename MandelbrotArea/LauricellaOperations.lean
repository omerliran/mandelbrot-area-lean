module

public import MandelbrotArea.LauricellaEquation
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Operations on two-variable polynomials
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Polynomial
variable {T : Plane}

public theorem plane_induction (H : (ℂ → ℂ → ℂ) → Prop)
    (rat : ∀ q : ℚ, H (fun _ _ ↦ (q:ℂ)))
    (fst : H (fun x _ ↦ x)) (snd : H (fun _ y ↦ y))
    (add : ∀ f g, H f → H g → H (fun x y ↦ f x y + g x y))
    (mul : ∀ f g, H f → H g → H (fun x y ↦ f x y * g x y))
    (T : Plane) : H (plane T) := by
  have base (U : Polynomial ℚ) : H (fun x _ ↦ aeval x U) := by
    induction U using Polynomial.induction_on with
    | C q => simpa using rat q
    | add p q hp hq =>
      simp only [_root_.map_add]
      exact add _ _ hp hq
    | monomial n q h =>
      simp only [pow_succ,← mul_assoc,_root_.map_mul,aeval_X]
      simp only [_root_.map_mul] at h
      exact mul _ _ h fst
  unfold plane
  induction T using Polynomial.induction_on with
  | C U => simpa using base U
  | add p q hp hq =>
    simp only [Polynomial.map_add,_root_.map_add]
    exact add _ _ hp hq
  | monomial n q h =>
    simp only [pow_succ,← mul_assoc,Polynomial.map_mul,_root_.map_mul,map_X,aeval_X]
    simp only [Polynomial.map_mul,_root_.map_mul] at h
    exact mul _ _ h snd

public theorem plane_analytic (T : Plane) (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun z ↦ plane T z (f z)) x :=
  plane_induction (fun G ↦ AnalyticAt ℂ (fun z ↦ G z (f z)) x)
    (fun _ ↦ analyticAt_const) analyticAt_id h (fun _ _ p q ↦ p.add q)
    (fun _ _ p q ↦ p.mul q) T

public theorem plane_expand (T : Plane) (h : Scalar S f) :
    Poly S (fun x z v ↦ plane T (x+z) (f x+v)) :=
  plane_induction (fun G ↦ Poly S (fun x z v ↦ G (x+z) (f x+v)))
    (fun q ↦ poly_const S (rat_mem q)) ((poly_scalar (scalar_id S)).add (poly_base S))
    ((poly_scalar h).add (poly_var S)) (fun _ _ p q ↦ p.add q) (fun _ _ p q ↦ p.mul q) T

public lemma alg_base {u : ℂ} (p : u ∈ Base x) : IsAlgebraic (Base x) u :=
  isAlgebraic_algebraMap (R:=Base x) (A:=ℂ) ⟨u,p⟩

public theorem plane_differential (T : Plane) (p : IsAlgebraic (Base x) (f x))
    (q : DifferentiableAt ℂ f x) :
    IsAlgebraic (Base x) (plane T x (f x)) ∧
    IsAlgebraic (Base x) (deriv (fun z ↦ plane T z (f z)) x -
      deriv (plane T x) (f x) * deriv f x) ∧
    DifferentiableAt ℂ (fun z ↦ plane T z (f z)) x ∧
    DifferentiableAt ℂ (plane T x) (f x) := by
  refine plane_induction (fun G ↦ IsAlgebraic (Base x) (G x (f x)) ∧
    IsAlgebraic (Base x) (deriv (fun z ↦ G z (f z)) x -
      deriv (G x) (f x) * deriv f x) ∧
    DifferentiableAt ℂ (fun z ↦ G z (f z)) x ∧
    DifferentiableAt ℂ (G x) (f x)) ?_ ?_ ?_ ?_ ?_ T
  · intro r
    exact ⟨alg_base ⟨Polynomial.C r,by simp⟩,by simp; apply alg_base; exact zero_mem _,differentiableAt_const _,differentiableAt_const _⟩
  · exact ⟨alg_base ⟨X,aeval_X _⟩,by simp; apply alg_base; exact one_mem _,differentiableAt_id,differentiableAt_const _⟩
  · exact ⟨p,by simp; apply alg_base; exact zero_mem _,q,differentiableAt_id⟩
  · rintro u v ⟨a,b,c,d⟩ ⟨r,s,t,l⟩
    refine ⟨a.add r,?_,c.add t,d.add l⟩
    rw [deriv_fun_add c t,deriv_fun_add d l]
    convert! b.add s using 1
    ring
  · rintro u v ⟨a,b,c,d⟩ ⟨r,s,t,l⟩
    refine ⟨a.mul r,?_,c.mul t,d.mul l⟩
    rw [deriv_fun_mul c t,deriv_fun_mul d l]
    convert! (b.mul r).add (a.mul s) using 1
    ring

end
end MandelbrotArea.Lauricella
