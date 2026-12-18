module

public import MandelbrotArea.BlockCost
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
# An upper derivative bound before a large pullback

The number of time blocks enters linearly. A bound on the derivative
after the next step is obtained at the same eligible time.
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

variable {s : ℕ}

public lemma Hit.price_bound (h : Hit c R τ X i r) (z : InfiniteReturns c)
    (p : 0 < R) (u : 0 < τ) (l : ‖(dyn c i)⁻¹‖ ≤ B) :
    r-‖critical i c‖ ≤ 49152/τ * B :=
  (h.price z p u).trans (mul_le_mul_of_nonneg_left l (by positivity))

public theorem Trail.balance (h : Trail c R τ X n r) (z : InfiniteReturns c)
    (p : 0 < R) (u : 0 < τ) :
    ∃ I F, Intervals c R τ X n r I F ∧
      128*R-r ≤ 49152/τ*∑ i ∈ I, ‖(dyn c i)⁻¹‖ := by
  induction h with
  | start =>
    exact ⟨∅,fun _ ↦ 0,⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,fun _ l r ↦ (l.not_ge r).elim⟩,by simp⟩
  | skip _ ih =>
    obtain ⟨I,F,t,e⟩ := ih
    exact ⟨I,F,⟨fun i a ↦ ⟨Nat.lt_succ_of_lt (t.hits i a).1,(t.hits i a).2⟩,
      t.order,t.cover⟩,e⟩
  | @drop i a _ b ih =>
    obtain ⟨I,F,t,e⟩ := ih
    refine ⟨_,_,t.add b,?_⟩
    have d : i ∉ I := fun w ↦ lt_irrefl _ (t.hits _ w).1
    rw [Finset.sum_insert d,mul_add]
    linarith [b.price z p u]

public theorem Trail.short (h : Trail c R τ X n r) (t : r < 64*R)
    (z : InfiniteReturns c) (p : 0 < R) (u : 0 < τ)
    (a : clearance c (s-1) (640*R)) (w : n ≤ s*k) :
    ∃ i < n, ∃ ρ, Hit c R τ X i ρ ∧
      τ*R*‖dyn c i‖ < 1536*k ∧ τ*‖dyn c (i+1)‖ < 393216*k := by
  obtain ⟨I,F,d,l⟩ := h.balance z p u
  obtain ⟨j,b,_⟩ := d.cover _ t (by linarith)
  obtain ⟨i,v,m⟩ := I.exists_max_image (fun i ↦ ‖(dyn c i)⁻¹‖) ⟨j,b⟩
  have e (j) (k : j ∈ I) := (d.hits _ k).2.1
  have A := subset_cost z (show 0 < 128*R by positivity)
    (s:=s) (I:=I) (by rwa [show 5*(128*R) = 640*R by ring])
    (fun j y ↦ ⟨(d.hits _ y).1,(e j y).lt.le.trans (e j y).2.1⟩)
    (norm_nonneg _) m w
  have y : τ*R < 1536*k*‖(dyn c i)⁻¹‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ u] at l
    linarith only [l,A,mul_lt_mul_of_pos_right t u]
  rw [norm_inv,← div_eq_mul_inv,lt_div_iff₀ (norm_pos_iff.mpr (z.nonzero _))] at y
  refine ⟨i,(d.hits i v).1,F i,e i v,y,?_⟩
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [y,mul_le_mul_of_nonneg_right ((e i v).lt.le.trans (e i v).2.1)
    (show 0 ≤ τ*‖dyn c i‖ by positivity)]

public theorem level_short (z : InfiniteReturns c) (t : Level c (n+1) U V)
    (w : n+1 ≤ s*k)
    (a : ∀ x ∈ filled ((quad c)^[n+1]) U, clearance c (s-1) (1280*‖x‖)) :
    ∃ i ≤ n, Eligible c i ∧ (∃ x ∈ filled ((quad c)^[n+1]) U, ‖critical i c‖ < 256*‖x‖) ∧
      (∀ x ∈ filled ((quad c)^[n+1]) U, ‖x‖*‖dyn c i‖ < 6144*k) ∧
      ‖dyn c (i+1)‖ < 3145728*k := by
  obtain ⟨R,p,⟨⟨x,b,rfl⟩,e⟩,j,v,_,r,h,l⟩ := level_loss z t
  obtain ⟨i,u,ρ,m,y,g⟩ := h.short l z (by positivity) (by norm_num)
    (s:=s) (by rw [show 640*(2*‖x‖)=1280*‖x‖ by ring]; exact a _ b)
    (show j+1 ≤ s*k by omega)
  refine ⟨i,by omega,m.eligible,⟨x,b,by linarith [m.lt,m.2.1]⟩,fun t d ↦ ?_,by linarith⟩
  have f : ‖t‖ ≤ ‖x‖ := e (mem_image_of_mem _ d)
  linarith [mul_le_mul_of_nonneg_right f (norm_nonneg (dyn c i))]

end
end MandelbrotArea.Periods.Renorm.Contraction
