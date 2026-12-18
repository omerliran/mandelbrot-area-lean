module

public import MandelbrotArea.ContactFejer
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Detection of a nearby center using finitely many Taylor coefficients

A successful test at radius r forces a zero inside. A zero at radius
at most r/2 forces a successful test, even in case of ties.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


open CenterCount

@[expose] public def Signal (c : ℂ) (n : ℕ) (r : ℝ) :=
  ∃ i < 4*2^n, (2:ℝ)^n < r^((n+2)*(i+1)) * ‖moment c n ((n+2)*(i+1)-1)‖

public lemma detects (e : critical n c ≠ 0) (p : 0 < r)
    (t : (2:ℝ)^n < r^(j+1) * ‖moment c n j‖) :
    ∃ a ∈ ball c r, critical n a = 0 := by
  by_contra! h
  apply t.not_ge
  rw [power_sums e]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ r^(j+1))).trans
  rw [Finset.mul_sum]
  apply le_trans (b:=∑ _a ∈ params n 0, (1:ℝ))
  · apply Finset.sum_le_sum
    intro a b
    rw [mem (Nat.zero_le _),CenterCount.at_zero] at b
    have q : r ≤ ‖c-a‖ := by
      rw [← dist_eq_norm,dist_comm,← not_lt,← mem_ball]
      exact fun v ↦ h a v b
    rw [norm_inv,norm_pow,← div_eq_mul_inv]
    exact div_le_one_of_le₀ (pow_le_pow_left₀ p.le q _) (by positivity)
  simp [card (Nat.zero_le n)]

public lemma Signal.sound (b : Signal c n r) (e : critical n c ≠ 0) (p : 0 < r) :
    ∃ a ∈ ball c r, critical n a = 0 := by
  obtain ⟨i,_,v⟩ := b
  apply detects (j:=(n+2)*(i+1)-1) e p
  rwa [Nat.sub_add_cancel (show 1 ≤ (n+2)*(i+1) from Nat.mul_pos (by omega) (by omega))]

public lemma strong_moment (e : critical n c ≠ 0) (b : a ∈ params n 0)
    (d : ∀ y ∈ params n 0, ‖c-a‖ ≤ ‖c-y‖) (m : ℕ) :
    ∃ i < 4*2^n, 1/4 < ‖c-a‖^(m*(i+1)) *
      ‖∑ y ∈ params n 0, ((c-y)^(m*(i+1)))⁻¹‖ := by
  let t := fun y ↦ ((c-a)/(c-y))^m
  have v (y) (k : y ∈ params n 0) : ‖t y‖ ≤ 1 := by
    unfold t
    rw [norm_pow,norm_div]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (d y k) (norm_nonneg _))
  obtain ⟨i,u,w⟩ := large_power v b (by simp [t,div_self (avoids e b)])
  rw [card (Nat.zero_le n)] at u
  refine ⟨i,u,?_⟩
  unfold t at w
  simp only [← pow_mul,div_pow] at w
  simpa only [div_eq_mul_inv,← Finset.mul_sum,norm_mul,norm_pow] using w

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
