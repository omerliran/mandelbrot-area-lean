module

public import MandelbrotArea.ShortLoss
public import MandelbrotArea.InvertedSheet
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
# Applying the packing geometry to critical returns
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

variable {X : ℕ → ℂ} {F : ℕ → ℝ}

public lemma earlier_center (u : Pullback c 0 j r g) (v : Pullback c 0 i R f)
    (e : i < j) : f 0 ∉ g '' disk := by
  have x : point c (f 0) i = 0 := by
    change (quad c)^[i] (f 0) = 0
    simpa using v.solves _ Charts.center_mem
  have b : mulAt c (f 0) j = 0 := by
    clear u
    induction j,e using Nat.le_induction with
    | base => rw [mulAt_step,x,mul_zero,zero_mul]
    | succ j _ ih => rw [mulAt_step,ih,mul_zero]
  rintro ⟨w,t,d⟩
  have a := u.slope t
  rw [d,b,norm_zero,zero_mul] at a
  exact u.pos.ne a

@[expose] public def charge (c : ℂ) (τ r : ℝ) (i : ℕ) :=
  τ*(r-‖critical i c‖)*‖dyn c i‖ / 524288

public lemma Hit.high (t : Hit c R τ X i r) (z : InfiniteReturns c)
    (v : 0 < R) (u : 0 < τ) (a : 1048576 ≤ τ*R*‖dyn c i‖) :
    r-‖critical i c‖ < R := by
  have e := t.price z v u
  have d := norm_pos_iff.mpr (z.nonzero i)
  rw [norm_inv,← div_eq_mul_inv,le_div_iff₀ d,le_div_iff₀ u] at e
  apply lt_of_mul_lt_mul_left _ u.le
  apply lt_of_mul_lt_mul_right _ d.le
  linarith

/-- One inverted sheet carries the normalized loss at a hit. -/
public structure Turn (c : ℂ) (R τ : ℝ) (i : ℕ) (r : ℝ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  chart : Pullback c 0 i r g
  mark : Univalent.Mark g c v (τ*R^2)
  size : τ*R^2 ≤ 2*dist (g 0) c
  large : 160*(1-‖v‖)*‖deriv g v‖ ≤ τ*R^2
  nn : 0 ≤ charge c τ r i
  paid : 32 * charge c τ r i * ‖deriv g v‖ ≤ τ*R^2*(1-‖v‖)

public lemma Hit.turn (t : Hit c R τ X i r) (z : InfiniteReturns c)
    (p : 0 < R) (u : 0 < τ) (a : 1048576 ≤ τ*R*‖dyn c i‖) :
    ∃ g v, Turn c R τ i r g v := by
  have gap := t.high z p u a
  have hr := t.lt
  obtain ⟨l,b,g,w,⟨v,d,e⟩,_,_,⟨m,k,rfl⟩,j⟩ := t
  have n := center_eq w d
  rw [e,← critical_eq] at n
  have h : 1/2 ≤ ‖v‖ := by
    by_contra! f
    linarith [mul_lt_mul_of_pos_left f w.pos]
  have s := w.slope d
  rw [e] at s
  change ‖dyn c i‖ * ‖deriv g v‖ = r at s
  have q : c ∉ g '' ball 0 (1/2) := by
    rintro ⟨x,t,t'⟩
    have y := w.inj (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) t) d (t'.trans e.symm)
    exact h.not_gt (y ▸ mem_ball_zero_iff.mp t)
  have D := norm_pos_iff.mpr (z.nonzero i)
  have V := mem_ball_zero_iff.mp d
  refine ⟨g,v,w,⟨⟨w.ana,w.inj⟩,by positivity,norm_pos_iff.mp (by linarith),V,e⟩,?_,?_,?_,?_⟩
  · linarith [outside_half w.ana w.inj q (mem_closedBall_zero_iff.mp k),
      dist_triangle (g m) (g 0) c,dist_nonneg (x:=g 0) (y:=c)]
  · apply le_of_mul_le_mul_right _ D
    linarith only [mul_le_mul_of_nonneg_right a p.le,b,s,
      mul_nonneg (norm_nonneg v) (mul_nonneg (norm_nonneg (deriv g v)) D.le),p]
  · unfold charge
    have := sub_pos.mpr hr
    positivity
  unfold charge
  rw [n,show 32 * (τ * (r-r*‖v‖) * ‖dyn c i‖ / 524288) * ‖deriv g v‖ =
    τ * (1-‖v‖) * (r * (‖dyn c i‖ * ‖deriv g v‖))/16384 by ring,s]
  have t : r^2 ≤ (128*R)^2 := pow_le_pow_left₀ w.pos.le b 2
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ τ*(1-‖v‖) from
    mul_nonneg u.le (sub_nonneg.mpr V.le))]

end
end MandelbrotArea.Periods.Renorm.Contraction
