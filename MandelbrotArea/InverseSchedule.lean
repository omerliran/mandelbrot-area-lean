module

public import MandelbrotArea.InverseLoss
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
# A radius schedule using only univalent times

A disk of initial radius 128 R is reduced at each eligible return.
A bound on total inverse derivative at small returns keeps the final
radius above 64 R. Every actual critical encounter costs enough to
place the inner pullback inside the prescribed critical neighborhood.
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

@[expose] public def Eligible (c : ℂ) (n : ℕ) :=
  ∃ r g, Pullback c 0 n r g ∧ c ∈ g '' disk

@[expose] public def Light (c : ℂ) (L δ : ℝ) :=
  ∀ r : ℝ, 0 < r → r ≤ δ → ∀ I : Finset ℕ,
    (∀ i ∈ I, Eligible c i ∧ ‖critical i c‖ ≤ r) →
    2*L * (∑ i ∈ I, ‖(dyn c i)⁻¹‖) ≤ r

public structure Schedule (c : ℂ) (L R : ℝ) (F : ℕ → ℝ) : Prop where
  pos : 0 < R
  low : ∀ i, 64*R ≤ F i
  high : ∀ i, F i ≤ 128*R
  anti : ∀ i, F (i+1) ≤ F i
  pay : ∀ i, Eligible c i → ‖critical i c‖ ≤ 128*R →
    F (i+1) + L*‖(dyn c i)⁻¹‖ = F i

public lemma schedule (h : Light c L δ) (a : 0 < L) (p : 0 < R) (b : 128*R ≤ δ) :
    ∃ F, Schedule c L R F := by
  classical
  let test (i : ℕ) := Eligible c i ∧ ‖critical i c‖ ≤ 128*R
  let I (n : ℕ) := (Finset.range n).filter test
  let F (n : ℕ) := 128*R - L * ∑ i ∈ I n, ‖(dyn c i)⁻¹‖
  have t (n) : F (n+1) = F n - L * (if test n then ‖(dyn c n)⁻¹‖ else 0) := by
    unfold F I
    rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_range_succ,mul_add,sub_add_eq_sub_sub]
  refine ⟨F,p,fun n ↦ ?_,fun n ↦ ?_,fun i ↦ ?_,fun i u v ↦ ?_⟩
  · have f := h _ (by positivity) b (I n) (fun _ k ↦ (Finset.mem_filter.mp k).2)
    unfold F
    linarith
  · exact sub_le_self _ (by positivity)
  · rw [t]
    exact sub_le_self _ (by split <;> positivity)
  rw [t,ite_eq_left (show test i from ⟨u,v⟩),sub_add_cancel]

namespace Schedule
variable {F : ℕ → ℝ} (h : Schedule c L R F)
include h

public lemma positive (i) : 0 < F i := lt_of_lt_of_le (by have := h.pos; positivity) (h.low i)

public theorem encounter (s : InfiniteReturns c) (l : 0 < L) (t : 49152 < L*τ) (a : Pullback c 0 n (F n) g)
    (m : c ∈ g '' disk) (b : ‖critical n c‖ ≤ F (n+1)) :
    g '' closedBall 0 (1/64) ⊆ ball c (τ*R^2) := by
  have e := h.pay n ⟨_,_,a,m⟩ (b.trans (h.high _))
  obtain ⟨v,k,u⟩ := m
  rintro _ ⟨z,d,rfl⟩
  have i : 0 < ‖(dyn c n)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (s.nonzero _))
  have w := loss s a k u (mem_closedBall_zero_iff.mp d)
  have f := pow_le_pow_left₀ a.pos.le (h.high n) 2
  have l₀ : 0 < L * ‖(dyn c n)⁻¹‖ := mul_pos l i
  have upper : 3 * (F n)^2 * ‖(dyn c n)⁻¹‖ ≤ 49152 * R^2 * ‖(dyn c n)⁻¹‖ :=
    mul_le_mul_of_nonneg_right (by linarith) i.le
  apply mem_ball.mpr
  apply lt_of_mul_lt_mul_left _ l₀.le
  calc
    _ ≤ (F n-‖critical n c‖) * dist (g z) c :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ ≤ 49152*R^2 * ‖(dyn c n)⁻¹‖ := w.trans upper
    _ < _ := by
      linarith [mul_lt_mul_of_pos_right t (show 0 < R^2 * ‖(dyn c n)⁻¹‖ from
        mul_pos (sq_pos_of_pos h.pos) i)]

end Schedule

end
end MandelbrotArea.Periods.Renorm.Contraction
