module

public import MandelbrotArea.CarvedBalance
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Following the first wide connected pullback
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

@[expose] public def trace (c : ℂ) (S : Set ℂ) (n i : ℕ) := (quad c)^[n-i] '' S

public lemma steps (l : i < n) :
    MapsTo (quad c) (trace c S n (i+1)) (trace c S n i) := by
  rintro _ ⟨x,m,rfl⟩
  exact ⟨x,m,by rw [show n-i=n-(i+1)+1 by omega,iterate_succ_apply']⟩

public lemma connected (h : First c R τ n S) (i : ℕ) :
    IsPreconnected (trace c S n i) :=
  h.wide.1.image _ (entire c (n-i)).continuous.continuousOn

public lemma lands (h : First c R τ n S) (l : i ≤ n) :
    MapsTo ((quad c)^[i]) (trace c S n i) (ball 0 R) := by
  rintro _ ⟨x,m,rfl⟩
  rw [← iterate_add_apply,Nat.add_sub_of_le l]
  exact h.wide.2.2.1 m

/-- An early trace confined to a disk about c would give an earlier wide pullback. -/
public lemma wide_at (h : First c R τ n S) (q : τ ≤ 1/8) (l : i ≤ n) :
    ∃ y ∈ trace c S n i, τ*R^2 ≤ dist y c := by
  rcases l.eq_or_lt with rfl|m
  · obtain ⟨y,p,d⟩ := h.wide.2.2.2
    exact ⟨y,⟨y,p,by simp⟩,d.le⟩
  by_contra! t
  apply h.earlier (n-(i+1)) (by omega) S
  refine ⟨h.wide.1,h.wide.2.1,?_,h.wide.2.2.2⟩
  intro z p
  have a := t _ (steps m (mem_image_of_mem ((quad c)^[n-(i+1)]) p))
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at a
  rw [mem_ball_zero_iff]
  have b := h.pos
  exact lt_of_pow_lt_pow_left₀ 2 b.le (by
    linarith [mul_le_mul_of_nonneg_right q (sq_nonneg R),sq_nonneg R])

public structure Visit (c : ℂ) (R τ : ℝ) (i : ℕ) (f g : ℂ → ℂ) (v : ℂ) : Prop where
  chart : Chart c R i f g
  depth : 256*R ≤ ‖deriv f 0‖
  inside : v ∈ disk
  here : g v = c
  wide : ∃ z, ‖z‖ ≤ 1/64 ∧ τ*R^2 ≤ dist (g z) c

public lemma visit (s : First c R τ n S) (q : τ ≤ 1/8) (l : i ≤ n)
    (h : Chart c R i f g) (a : 256*R ≤ ‖deriv f 0‖) (b : trace c S n i ⊆ g '' disk)
    (m : v ∈ disk) (e : g v = c) : Visit c R τ i f g v := by
  obtain ⟨y,u,p⟩ := wide_at s q l
  obtain ⟨z,w,rfl⟩ := h.inner a b (lands s l) u
  exact ⟨h,a,m,e,z,(mem_ball_zero_iff.mp w).le,p⟩

public lemma Visit.paid (h : Visit c R τ i f g v) (d : Budget C) (p : 0 < R) (q : 0 < τ)
    (t : limit C ≤ τ*R*‖dyn c i‖) : 1/2 ≤ ‖v‖ ∧ Payment c R τ i g v := by
  obtain ⟨z,k,o⟩ := h.wide
  exact h.chart.pay p q h.inside h.here k o
    ((by unfold limit; linarith [d.1] : 1048576 ≤ limit C).trans t)

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
