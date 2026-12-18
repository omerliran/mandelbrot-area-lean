module

public import MandelbrotArea.ContinueInverse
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
# The first critical encounter viewed from the target

At a connected pullback either the inverse chart continues to the
end or one of the intermediate images lies in the concentric disk
of half the original radius. In the latter case the remaining part
of the orbit, after the one quadratic step, is still univalent.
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

@[expose] public def RegularPart (c : ℂ) (R : ℝ) (n : ℕ) (S : Set ℂ) :=
  ∃ r g, 64*R ≤ r ∧ r ≤ 128*R ∧ Pullback c 0 n r g ∧ S ⊆ g '' closedBall 0 (1/64)

@[expose] public def Split (c : ℂ) (R : ℝ) (n : ℕ) (S : Set ℂ) :=
  ∃ j k : ℕ, n = k+(j+1) ∧ MapsTo ((quad c)^[j]) S (ball 0 (R/2)) ∧
    RegularPart c R k ((quad c)^[j+1] '' S)

public lemma Split.prepend (v : Split c R n (quad c '' S)) : Split c R (n+1) S := by
  obtain ⟨j,k,rfl,t,u⟩ := v
  refine ⟨j+1,k,by omega,?_,?_⟩
  · intro z m
    rw [iterate_succ_apply]
    exact t (mem_image_of_mem _ m)
  rwa [iterate_succ,image_comp]

namespace Schedule
variable {F : ℕ → ℝ} (h : Schedule c L R F)
include h

public lemma cut (p : Pullback c 0 n (F n) g) (s : IsPreconnected S)
    (v : MapsTo ((quad c)^[n]) S (ball 0 R)) (m : (S ∩ (g '' disk)).Nonempty) :
    (∃ f, Pullback c 0 n (F (n+1)) f ∧ S ⊆ f '' disk ∧ f '' disk ⊆ g '' disk) := by
  obtain ⟨f,a,b,d⟩ := restrict_disk p (h.positive (n+1)) (h.anti _)
  have j := (small_piece p (h.low _) s v m).trans (image_mono
    (show closedBall (0:ℂ) (1/64) ⊆ disk from closedBall_subset_ball (by norm_num)))
  exact ⟨_,a,fun z t ↦ d _ (j t) ((mem_ball_zero_iff.mp (v t)).trans_le
    (by linarith [h.pos,h.low (n+1)])),b⟩

public theorem first (u : InfiniteReturns c) (l : 0 < L) (w : 49152 < L*τ)
    (d : τ ≤ 1/8) (s : IsPreconnected S) (t : S.Nonempty)
    (v : MapsTo ((quad c)^[n]) S (ball 0 R)) :
    (∃ g, Pullback c 0 n (F n) g ∧ (S ∩ (g '' disk)).Nonempty) ∨ Split c R n S := by
  induction n generalizing S with
  | zero =>
    obtain ⟨x,b⟩ := t
    obtain ⟨g,a,j⟩ := start (c:=c) (h.positive 0)
      (ball_subset_ball (by linarith [h.pos,h.low 0] : R ≤ F 0) (v b))
    exact .inl ⟨g,a,_,b,j⟩
  | succ n ih =>
    have J : MapsTo ((quad c)^[n]) (quad c '' S) (ball 0 R) := by
      rintro _ ⟨x,m,rfl⟩
      exact v m
    have K : IsPreconnected (quad c '' S) :=
      s.image _ (entire c 1).continuous.continuousOn
    rcases ih K (t.image _) J with ⟨g,a,m⟩|b
    · obtain ⟨f,p,q,r⟩ := h.cut a K J m
      by_cases e : c ∈ f '' disk
      · have o := small_piece a (h.low _) K J m
        have b : ‖critical n c‖ ≤ F (n+1) := by
          obtain ⟨v,z,k⟩ := e
          have H := center_eq p z
          rw [k,← critical_eq] at H
          rw [H]
          exact mul_le_of_le_one_right p.pos.le (mem_ball_zero_iff.mp z).le
        have A := o.trans (h.encounter u l w a (r e) b)
        refine .inr ⟨0,n,rfl,fun x b ↦ ?_,_,_,h.low _,h.high _,a,o⟩
        have j := mem_ball.mp (A (mem_image_of_mem _ b))
        rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at j
        change x ∈ ball 0 (R/2)
        rw [mem_ball_zero_iff]
        nlinarith [h.pos,mul_le_mul_of_nonneg_right d (sq_nonneg R)]
      obtain ⟨x,b⟩ := t
      obtain ⟨G,t',a'⟩ := next p e (q (mem_image_of_mem _ b))
      exact .inl ⟨G,t',_,b,a'⟩
    exact .inr b.prepend

end Schedule

end
end MandelbrotArea.Periods.Renorm.Contraction
