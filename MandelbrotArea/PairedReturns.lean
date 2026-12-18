module

public import MandelbrotArea.LevelLoss
public import MandelbrotArea.AnnularMass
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
# Weighted inverse derivatives at complementary return times

The far end of a pullback branch and the point on the chosen backward
orbit both pay for the same loss. With a critical orbit ending at n,
the weight uses the distance to the critical value at time n-i.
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

@[expose] public def share (c : ℂ) (R τ : ℝ) (X : ℕ → ℂ) (i : ℕ) :=
  R^2/(τ*R^2 + dist (X i) c) * ‖(dyn c (i+1))⁻¹‖

public lemma share_nonneg (p : 0 < τ) : 0 ≤ share c R τ X i := by
  unfold share
  positivity

public theorem Hit.both (h : Hit c R τ X i r) (s : InfiniteReturns c) :
    (r-‖critical i c‖)*(τ*R^2 + dist (X i) c) ≤ 98304*R^2*‖(dyn c i)⁻¹‖ := by
  have e := h.lt
  obtain ⟨_,l,g,b,⟨v,t,u⟩,⟨z,k,w⟩,_,⟨y,m,rfl⟩,d⟩ := h
  have j := loss s b t u (mem_closedBall_zero_iff.mp k)
  rw [w] at j
  have f := loss s b t u (mem_closedBall_zero_iff.mp m)
  linarith only [j,f,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr e.le),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.pos.le l 2) (norm_nonneg (dyn c i)⁻¹)]

public theorem Hit.bill (h : Hit c R τ X i r) (s : InfiniteReturns c) (p : 0 < R)
    (q : 0 < τ) : r-‖critical i c‖ ≤ 25165824*R*share c R τ X i := by
  have e := h.lt.le.trans h.2.1
  have a := h.both s
  rw [cost_identity s i] at a
  unfold share
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [a,mul_le_mul_of_nonneg_right e
    (show 0 ≤ R^2*‖(dyn c (i+1))⁻¹‖ by positivity)]

public theorem Trail.spend (h : Trail c R τ X n r) (s : InfiniteReturns c)
    (p : 0 < R) (q : 0 < τ) :
    ∃ I F, Intervals c R τ X n r I F ∧
      128*R-r ≤ 25165824*R*∑ i ∈ I, share c R τ X i := by
  induction h with
  | start =>
    exact ⟨∅,fun _ ↦ 0,⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim,fun _ l r ↦ (l.not_ge r).elim⟩,by simp⟩
  | skip _ ih =>
    obtain ⟨I,F,t,u⟩ := ih
    exact ⟨I,F,⟨fun i a ↦ ⟨Nat.lt_succ_of_lt (t.hits i a).1,(t.hits i a).2⟩,
      t.order,t.cover⟩,u⟩
  | @drop i a _ b ih =>
    obtain ⟨I,F,t,u⟩ := ih
    refine ⟨_,_,t.add b,?_⟩
    have d : i ∉ I := fun w ↦ lt_irrefl _ (t.hits _ w).1
    rw [Finset.sum_insert d,mul_add]
    linarith [b.bill s p q]

public theorem Trail.paired (h : Trail c R τ X n r) (s : InfiniteReturns c)
    (p : 0 < R) (q : 0 < τ) (t : r < 64*R) :
    ∃ I F, Intervals c R τ X n r I F ∧ 1 < 393216*∑ i ∈ I, share c R τ X i := by
  obtain ⟨I,F,d,u⟩ := h.spend s p q
  refine ⟨_,_,d,?_⟩
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [u,t]

public lemma complementary (l : i < n) :
    share c R τ (trackBack c n) i =
      R^2/(τ*R^2 + ‖critical (n-i-1) c‖^2) * ‖(dyn c (i+1))⁻¹‖ := by
  unfold share
  rw [trackBack,dist_eq_norm,critical_eq,
    show n-i = n-i-1+1 by omega,iterate_succ_apply',← critical_eq,quad,
    add_sub_cancel_right,norm_pow,Nat.add_sub_cancel]

end
end MandelbrotArea.Periods.Renorm.Contraction
