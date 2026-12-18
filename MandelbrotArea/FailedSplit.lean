module

public import MandelbrotArea.InverseMass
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
# A scale with no pullback decomposition

A single constant works for every infinitely renormalizable parameter.
At arbitrarily small radii there is a connected pullback for which both
the regular comparison and every earlier critical split fail.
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

public theorem failed_split :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/8 ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ n S, IsPreconnected S ∧ S.Nonempty ∧
        MapsTo ((quad c)^[n]) S (ball 0 R) ∧ ¬AdmitsSplit c R τ n S := by
  obtain ⟨I,d⟩ := net
  let τ : ℝ := 1/(8*10^I.card)
  have p : 0 < τ := by unfold τ; positivity
  have a : τ ≤ 1/8 := by
    unfold τ
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n:=I.card)])
  refine ⟨τ,p,a,fun c h δ u ↦ ?_⟩
  by_contra! t
  have k : Small c τ δ := ⟨h,p,a,u,fun {R} v w {n S} ↦ t R v w n S⟩
  obtain ⟨_,s⟩ := gate k u le_rfl ⟨I,d,by
    unfold τ
    field_simp
    norm_num⟩
  exact s.impossible

@[expose] public def Backward (c : ℂ) (x : ℕ → ℂ) (n : ℕ) :=
  ∀ i < n, quad c (x (i+1)) = x i

variable {X : ℕ → ℂ}

public lemma Backward.iterate (v : Backward c X n) (l : i ≤ j) (p : j ≤ n) :
    (quad c)^[j-i] (X j) = X i := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    rw [Nat.succ_sub l,iterate_succ_apply,v j p,ih (Nat.le_of_succ_le p)]

/-- A loss of radius at the univalent branch along the chosen itinerary. -/
@[expose] public def Hit (c : ℂ) (R τ : ℝ) (X : ℕ → ℂ) (i : ℕ) (r : ℝ) :=
  64*R ≤ r ∧ r ≤ 128*R ∧ ∃ g, Pullback c 0 i r g ∧ c ∈ g '' disk ∧
    X i ∈ g '' closedBall 0 (1/64) ∧
    ∃ y ∈ g '' closedBall 0 (1/64), τ*R^2 ≤ dist y c

public theorem Hit.lt (h : Hit c R τ X i r) : ‖critical i c‖ < r := by
  obtain ⟨_,_,g,b,⟨z,m,t⟩,_⟩ := h
  have d := center_eq b m
  rw [t,← critical_eq] at d
  rw [d]
  exact mul_lt_of_lt_one_right b.pos (mem_ball_zero_iff.mp m)

public lemma Hit.eligible (h : Hit c R τ X i r) : Eligible c i := by
  obtain ⟨_,_,g,b,d,_⟩ := h
  exact ⟨_,_,b,d⟩

public theorem Hit.price (h : Hit c R τ X i r) (s : InfiniteReturns c)
    (p : 0 < R) (q : 0 < τ) :
    r-‖critical i c‖ ≤ 49152/τ * ‖(dyn c i)⁻¹‖ := by
  have e := h.lt
  obtain ⟨_,l,g,a,⟨v,t,u⟩,_,_,⟨z,k,rfl⟩,b⟩ := h
  have d := loss s a t u (mem_closedBall_zero_iff.mp k)
  rw [div_mul_eq_mul_div,le_div_iff₀ q]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [d,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr e.le),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.pos.le l 2) (norm_nonneg (dyn c i)⁻¹)]

end
end MandelbrotArea.Periods.Renorm.Contraction
