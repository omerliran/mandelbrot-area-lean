module

public import MandelbrotArea.RealMotion
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Compare a real precritical orbit to both ends of every
return interval. Only the signs of the precritical orbit are needed.
The endpoints of each extended interval propagate the two
cross-ratio inequalities.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {x : ℂ} {A B z : ℝ}

@[expose] public def realMark (c : ℝ) (x : ℂ) (i : ℕ) :=
  ((quad (c:ℂ))^[i-1] x).re

@[expose] public def realWeight (c : ℝ) (x : ℂ) (i : ℕ) :=
  ‖(orbit c x (i-1)).2‖

public structure Shadow (c : ℝ) (q : ℕ) (x : ℂ) : Prop where
  ends : (quad (c:ℂ))^[q-1] x = 0
  real : ∀ i, 0 < i → i ≤ q → ((quad (c:ℂ))^[i-1] x).im = 0
  signs : ∀ i, 0 < i → i < q → 0 < realMark c x i * Q c i

public lemma Anchor.shadow (w : Row c q)
    (h : Anchor (w.record.root:ℂ) r (q-1) g)
    (b : (c:ℂ) ∈ ball (w.record.root:ℂ) r) : Shadow c q (g c) := by
  have l := w.record.leg.lt.le
  refine ⟨h.pull.ends _ b,fun i hi v ↦
    (h.backward_signs l b (i := i-1) (by omega) c (left_mem_Icc.mpr l)).1,?_⟩
  intro i hi v
  have t := (h.backward_signs l b (i := i-1) (by omega) c (left_mem_Icc.mpr l)).2 (by omega)
  rw [Nat.sub_add_cancel hi] at t
  exact RealBounds.pos_trans t (pos_swap (w.record.same hi v))

namespace Shadow
variable (h : Shadow c q x)
include h

public lemma coe (p : 0 < i) (u : i ≤ q) :
    (realMark c x i:ℂ) = (quad (c:ℂ))^[i-1] x :=
  Complex.ext rfl ((h.real _ p u).symm)

public lemma next (p : 0 < i) (u : i < q) :
    realMark c x (i+1) = realMap c (realMark c x i) := by
  apply Complex.ofReal_injective
  rw [h.coe (Nat.succ_pos _) u, Nat.succ_sub_one,realMap,Complex.ofReal_add,Complex.ofReal_pow,
    h.coe p u.le,← Nat.sub_add_cancel p,iterate_succ_apply',Nat.sub_add_cancel p]
  rfl

public lemma weight (p : 0 < i) (u : i < q) :
    realWeight c x (i+1) = |2*realMark c x i| * realWeight c x i := by
  rw [realWeight,realWeight,Nat.add_sub_cancel,← Nat.sub_add_cancel p,orbit,
    Nat.sub_add_cancel p,(state _ _ _).1,← h.coe p u.le,norm_mul,norm_mul,
    show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

public lemma control (w : Track c q) (p : 0 < i) (u : i ≤ q) (b : Collar c q i A B)
    (f : z = A ∨ z = B) (v : j = 0 ∨ j = q) :
    Controls (realWeight c x i * |x.re-Q c (1+j)|) (realMark c x i) (Q c (i+j)) z := by
  induction i,p using Nat.le_induction generalizing A B z with
  | base =>
    simpa only [realWeight,Nat.sub_self,orbit,norm_one,one_mul,realMark,iterate_zero_apply]
      using Controls.base x.re (Q c (1+j)) z
  | succ i p ih =>
    obtain ⟨L,R,k,t⟩ := b.pull w p u
    obtain ⟨y,hy,rfl⟩ : ∃ y, (y = L ∨ y = R) ∧ z = realMap c y := by
      rcases f with rfl|rfl <;> rcases t with ⟨_,d,e⟩|⟨_,d,e⟩
      · exact ⟨L,Or.inl rfl,d⟩
      · exact ⟨R,Or.inr rfl,d⟩
      · exact ⟨R,Or.inr rfl,e⟩
      · exact ⟨L,Or.inl rfl,e⟩
    have a := k.contains (in_first c q i)
    have d := k.contains (show Q c (i+j) ∈ tile c q i from by
      rcases v with rfl|rfl; exact in_first _ _ _; exact in_last _ _ _)
    have e := h.signs i p u
    rw [mem_Ioo] at a d
    rw [h.weight p u,mul_assoc,h.next p u,Nat.succ_add i j,Q_next c (i+j)]
    apply (ih (Nat.le_of_succ_le u) k hy).branch c
    rcases t with ⟨n,_,_⟩|⟨n,_,_⟩
    · exact Or.inl ⟨pos_of_mul_pos_left e (by linarith),by linarith,
        by rcases hy with rfl|rfl <;> linarith⟩
    · exact Or.inr ⟨neg_of_mul_pos_left e (by linarith),by linarith,
        by rcases hy with rfl|rfl <;> linarith⟩

end Shadow

end
end MandelbrotArea.Rigidity
