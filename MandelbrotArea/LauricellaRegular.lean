module

public import MandelbrotArea.LauricellaDivide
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
# Normalization at a regular branch
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

@[expose] public def Regular (S : Set ℂ) (f : ℂ → ℂ) :=
  IsOpen S ∧ Scalar S f ∧ ∃ P, Poly S P ∧
    (∀ x ∈ S, ∀ z, x + z ∈ S → P x z (f (x+z)-f x) = 0) ∧
    (∀ x ∈ S, deriv (fun v ↦ P x 0 v) 0 ≠ 0)

public structure Normal (S : Set ℂ) (f : ℂ → ℂ) (H B : ℂ → ℂ → ℂ → ℂ) : Prop where
  isOpen : IsOpen S
  scalar : Scalar S f
  polyH : Poly S H
  polyB : Poly S B
  base : ∀ x ∈ S, H x 0 0 = 0
  unit : ∀ x ∈ S, B x 0 0 = 1
  eqn : ∀ x ∈ S, ∀ z, x+z ∈ S → (f (x+z)-f x)*B x z (f (x+z)-f x) = H x z 0

public lemma Regular.normal (p : Regular S f) : ∃ H B, Normal S f H B := by
  obtain ⟨op,scalar,P,g,r,h⟩ := p
  obtain ⟨D,d,m⟩ := g.divide
  have s : ∀ x ∈ S, D x 0 0 ≠ 0 := by
    intro x e
    rw [← (d.slope (P:=P) e (m x 0)).deriv]
    exact h x e
  have a := d.scalar_zero.inv s
  refine ⟨fun x z v ↦ -1 * (P x z v * (D x 0 0)⁻¹),
    fun x z v ↦ D x z v * (D x 0 0)⁻¹,
    op,scalar,(poly_const _ (K.neg_mem K.one_mem)).mul (g.mul (poly_scalar a)),
    d.mul (poly_scalar a),?_,?_,?_⟩
  · intro x e
    have h : P x 0 0 = 0 := by simpa using r x e 0 (by simpa using e)
    simp [h]
  · intro x e
    exact mul_inv_cancel₀ (s x e)
  · intro x e z hz
    have h := r x e z hz
    rw [m] at h
    linear_combination (D x 0 0)⁻¹ * h

variable {H B : ℂ → ℂ → ℂ → ℂ}

@[expose] public def den (f : ℂ → ℂ) (B : ℂ → ℂ → ℂ → ℂ) (x z : ℂ) :=
  B x z (f (x+z)-f x)

@[expose] public def residual (H B : ℂ → ℂ → ℂ → ℂ) (x z v : ℂ) :=
  1 - B x z (H x z 0 * v)

public lemma Normal.polynomial_residual (p : Normal S f H B) : Poly S (residual H B) := by
  have a := (p.polyH.comp (poly_const S K.zero_mem)).mul (poly_var S)
  unfold residual
  simpa only [neg_one_mul,← sub_eq_add_neg] using (poly_const S K.one_mem).add
    ((poly_const S (K.neg_mem K.one_mem)).mul (p.polyB.comp a))

public lemma Normal.residual_eq (p : Normal S f H B)
    (hx : x ∈ S) (hz : x+z ∈ S) (hu : den f B x z ≠ 0)
    (hv : v = (den f B x z)⁻¹) :
    f (x+z) - f x = H x z 0 * v ∧ v = 1 + (residual H B x z v - residual H B x 0 v)*v := by
  have q : f (x+z) - f x = H x z 0 * v := by
    rw [← p.eqn x hx z hz,hv,mul_assoc]
    change _ = _ * (den f B x z * (den f B x z)⁻¹)
    rw [mul_inv_cancel₀ hu,mul_one]
  refine ⟨q,?_⟩
  unfold residual
  rw [← q,p.base x hx,zero_mul,p.unit x hx,hv]
  change (den f B x z)⁻¹ = 1 + ((1 - den f B x z) - (1-1)) * (den f B x z)⁻¹
  field_simp
  ring

/-- Cancel every coefficient linear in v by multiplying the polynomial
equation by 1 - v·Q(x,z,0). This makes both multi-index weights positive. -/
@[expose] public def nonlinear (Q : ℂ → ℂ → ℂ → ℂ) (x z v : ℂ) :=
  Q x z v - Q x z 0 + v * Q x z 0 * (1 - Q x z v)

public lemma Poly.sub (p : Poly S P) (q : Poly S Q) : Poly S (fun x z v ↦ P x z v - Q x z v) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using p.add ((poly_const S
    (K.neg_mem K.one_mem)).mul q)

public lemma Poly.nonlinear (p : Poly S P) : Poly S (Lauricella.nonlinear P) := by
  have u := p.comp (poly_const S K.zero_mem)
  exact (p.sub u).add (((poly_var S).mul u).mul ((poly_const S K.one_mem).sub p))

public lemma Normal.nonlinear_eq (p : Normal S f H B)
    (hx : x ∈ S) (hz : x+z ∈ S) (hu : den f B x z ≠ 0)
    (hv : v = (den f B x z)⁻¹) :
    f (x+z) - f x = H x z 0 * v ∧
    v = 1 + (nonlinear (residual H B) x z v - nonlinear (residual H B) x 0 v -
      (nonlinear (residual H B) x z 0 - nonlinear (residual H B) x 0 0))*v := by
  obtain ⟨q,u⟩ := p.residual_eq hx hz hu hv
  have a (t) : residual H B x 0 t = 0 := by
    simp only [residual,p.base x hx,zero_mul,p.unit x hx,sub_self]
  refine ⟨q,?_⟩
  simp only [nonlinear,a,sub_zero,sub_self,mul_zero,zero_mul,add_zero] at u ⊢
  linear_combination (1 - v * residual H B x z 0) * u

end
end MandelbrotArea.Lauricella
