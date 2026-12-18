module

public import MandelbrotArea.CentralVisit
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
Tracing a small derivative at an arbitrary closest return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity


/-- The last critical value is less than R from zero and all earlier ones
are at least R/4 away. The last derivative is too small for a central chart. -/
public structure Observation (c : ℂ) (n : ℕ) (R : ℝ) : Prop where
  last : ‖critical n c‖ < R
  early : ∀ j < n, R/4 ≤ ‖critical j c‖
  weak : ‖dyn c (n+1)‖ < 1/8

namespace Observation
variable (t : Observation c n R)
include t

public lemma pos : 0 < R := (norm_nonneg _).trans_lt t.last

public lemma terminal (s : InfiniteReturns c) (a : Chart c R n f g)
    (l : 256*R ≤ ‖deriv f 0‖) (m : v ∈ disk) (e : g v = c) : False := by
  have y : Visit c R 0 n f g v :=
    ⟨a,l,m,e,0,by norm_num,by rw [zero_mul]; exact dist_nonneg⟩
  have b := t.weak
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at b
  linarith only [b,y.inside_loss s t.last.le]

public lemma first_leg (s : InfiniteReturns c) (b : i ≤ n)
    (a : Chart c R i f g) (l : 256*R ≤ ‖deriv f 0‖) (r : trace c {c} n i ⊆ g '' disk)
    (m : v ∈ disk) (e : g v = c) : Visit c R (1/16) i f g v := by
  have j : i < n := b.lt_of_ne (by rintro rfl; exact t.terminal s a l m e)
  have z : MapsTo ((quad c)^[i]) (trace c {c} n i) (ball 0 R) := by
    rintro _ ⟨x,h,rfl⟩
    rw [mem_singleton_iff] at h
    rw [← iterate_add_apply,Nat.add_sub_of_le b,h,← critical_eq]
    exact mem_ball_zero_iff.mpr t.last
  obtain ⟨w,k,y⟩ := a.inner l r z (mem_image_of_mem _ (mem_singleton c))
  refine ⟨a,l,m,e,w,(mem_ball_zero_iff.mp k).le,?_⟩
  rw [y,show n-i=n-i-1+1 by omega,iterate_succ_apply',← critical_eq,quad,
    dist_eq_norm,add_sub_cancel_right,norm_pow]
  have p := t.pos
  linarith only [pow_le_pow_left₀ (by positivity) (t.early (n-i-1) (by omega)) 2]

public theorem observe (s : InfiniteReturns c) (d : Saving α C) (u : Short σ (1/16)) :
    ∃ i < n, ∃ f g v w, Controlled c i f g v R (1/16) σ α C w ∧
      (quad c)^[n-i] c ∈ g '' ball 0 (1/64) := by
  have z : MapsTo ((quad c)^[n]) {c} (ball 0 R) := by
    rintro _ (rfl : _ = c)
    rw [← critical_eq]
    exact mem_ball_zero_iff.mpr t.last
  obtain ⟨i,b,f,g,v,r,k,m⟩ := follow_marked d s t.pos (by norm_num) u isPreconnected_singleton
    (mem_singleton c) z (fun _ l _ _ _ ↦ t.first_leg s l)
  have j : i < n := b.lt_of_ne (by rintro rfl; exact t.terminal s k.chart k.depth k.inside k.here)
  have y : (quad c)^[n-i] c ∈ g '' ball 0 (1/64) := by
    apply k.chart.inner k.depth r _ (mem_image_of_mem _ (mem_singleton c))
    rintro _ ⟨x,h,rfl⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le b]
    exact z h
  rcases lt_or_ge ‖v‖ (1/2) with l|l
  · exact ⟨_,j,_,_,_,_,k.center_control d s t.pos (by norm_num) u l,y⟩
  exact ⟨_,j,_,_,_,_,k.rim_control s t.pos (by norm_num) (by norm_num) u l
    (m.resolve_left l.not_gt),y⟩

end Observation

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
