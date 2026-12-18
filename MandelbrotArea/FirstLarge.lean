module

public import MandelbrotArea.LossIntervals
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# First large pullbacks through the critical value

A single constant works at arbitrarily small scales for all infinitely
renormalizable parameters. The first pullback reaching the prescribed
size does not admit an earlier split.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ}

variable {F : ℕ → ℝ}

@[expose] public def Wide (c : ℂ) (R τ : ℝ) (n : ℕ) (S : Set ℂ) : Prop :=
  IsPreconnected S ∧ c ∈ S ∧ MapsTo ((quad c)^[n]) S (ball 0 R) ∧
    ∃ y ∈ S, τ*R^2 < dist y c

public structure First (c : ℂ) (R τ : ℝ) (n : ℕ) (S : Set ℂ) : Prop where
  pos : 0 < R
  rate : 0 < τ
  wide : Wide c R τ n S
  earlier : ∀ i < n, ∀ T, ¬Wide c R τ i T

public theorem Hit.wide (h : Hit c R τ X i r) (q : 0 < τ) :
    ∃ S, Wide c r (τ/32768) i S := by
  obtain ⟨_,d,g,p,b,_,y,m,t⟩ := h
  have f := p.pos
  refine ⟨g '' disk,(convex_ball _ _).isPreconnected.image _ p.ana.continuousOn,b,
    ?_,y,image_mono (closedBall_subset_ball (by norm_num : (1:ℝ)/64 < 1)) m,?_⟩
  · rintro _ ⟨z,l,rfl⟩
    rw [mem_ball_zero_iff,center_eq p l]
    exact mul_lt_of_lt_one_right p.pos (mem_ball_zero_iff.mp l)
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.le d 2) q.le
  linarith [show 0 < τ*r^2 by positivity]

public theorem first_of_wide (p : 0 < R) (q : 0 < τ) (h : Wide c R τ n S) :
    ∃ i ≤ n, ∃ T, First c R τ i T := by
  classical
  have v : ∃ i T, Wide c R τ i T := ⟨_,_,h⟩
  obtain ⟨T,b⟩ := Nat.find_spec v
  exact ⟨_,Nat.find_min' v ⟨_,h⟩,T,p,q,b,fun i l T a ↦ Nat.find_min v l ⟨T,a⟩⟩

public theorem first_large :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/8 ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ n S, First c R τ n S := by
  obtain ⟨τ,p,h⟩ := partition
  have a : 0 < min (τ/32768) (1/8) := by positivity
  refine ⟨_,a,min_le_right _ _,fun c z δ d ↦ ?_⟩
  obtain ⟨R,q,b,X,n,r,I,F,_,t,w⟩ := h c z (δ/128) (by positivity)
  obtain ⟨i,k,_⟩ := t.cover _ w (by linarith)
  have m := (t.hits _ k).2.1
  have y : 0 < F i := lt_of_lt_of_le (by positivity) m.1
  obtain ⟨S,f,l,o,u,v,j⟩ := m.wide p
  have H : Wide c (F i) (min (τ/32768) (1/8)) i S :=
    ⟨f,l,o,u,v,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (sq_nonneg _)) j⟩
  obtain ⟨i,_,u⟩ := first_of_wide y a H
  exact ⟨_,y,by linarith [m.2.1],_,u⟩

public theorem First.fails (h : First c R τ n S) : ¬AdmitsSplit c R τ n S := by
  obtain ⟨p,t,v,y,m,b⟩ := h.wide
  rintro (⟨_,l⟩|⟨j,k,e,w,_⟩)
  · have f := l _ m _ t
    rw [dist_self] at f
    linarith
  exact h.earlier j (by omega) S ⟨p,t,w.mono_right
    (ball_subset_ball (half_lt_self h.pos).le),y,m,b⟩

public lemma First.visits (h : First c R τ n S) : ‖critical n c‖ < R :=
  by rw [critical_eq]; exact mem_ball_zero_iff.mp (h.wide.2.2.1 h.wide.2.1)

end
end MandelbrotArea.Periods.Renorm.Contraction
