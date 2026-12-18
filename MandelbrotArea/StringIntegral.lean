module

public import MandelbrotArea.StringArea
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# From local disk bounds to weighted sums by finite summation

Use a primitive of the weight. At a jump the mass already accumulated,
including that jump, is at most the squared distance of its center.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence

@[expose] public def RadialBound (I : Finset ℕ) (x m : ℕ → ℝ) : Prop :=
  (∀ i ∈ I, 0 ≤ m i) ∧
    ∀ j ∈ I, ∀ J ⊆ I, (∀ i ∈ J, x i ≤ x j) → ∑ i ∈ J, m i ≤ x j

namespace RadialBound
variable {x m : ℕ → ℝ}
variable (h : RadialBound I x m)
include h

public lemma integrate (g F : ℝ → ℝ)
    (d : ∀ a s t : ℝ, 0 ≤ s → 0 ≤ t → t+s ≤ a → t*g a ≤ F (t+s)-F s) :
    ∑ i ∈ I, m i * g (x i) ≤ F (∑ i ∈ I, m i) - F 0 := by
  induction I using Finset.induction_on_max_value x with
  | empty => simp
  | insert i I p b ih =>
    have u : I ⊆ insert i I := Finset.subset_insert _ _
    have a := Finset.mem_insert_self i I
    have f := ih ⟨fun _ k ↦ h.1 _ (u k),fun _ k _ v ↦ h.2 _ (u k) _ (v.trans u)⟩
    have v := h.2 i a _ Subset.rfl (by
      intro j e
      rcases Finset.mem_insert.mp e with rfl|m
      · exact le_rfl
      · exact b j m)
    rw [Finset.sum_insert p] at v
    rw [Finset.sum_insert p,Finset.sum_insert p]
    linarith only [f,d _ _ _ (Finset.sum_nonneg (fun _ k ↦ h.1 _ (u k))) (h.1 i a) v]

public theorem log_bound (p : 0 < B) :
    (∑ i ∈ I, m i / (B+x i)) ≤ Real.log (B+∑ i ∈ I, m i) - Real.log B := by
  have u := h.integrate (fun t ↦ (B+t)⁻¹) (fun t ↦ Real.log (B+t)) (by
    intro a s t l b e
    have y : 0 < B+a := by linarith
    have v : 0 < B+s := by positivity
    have z : 0 < B+(t+s) := by positivity
    have r := Real.log_le_sub_one_of_pos (div_pos v z)
    rw [Real.log_div v.ne' z.ne'] at r
    refine le_trans (b := t/(B+(t+s))) ?_ ?_
    · rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left b z (by linarith)
    · have k : t/(B+(t+s))+(B+s)/(B+(t+s)) = 1 := by rw [← add_div]; field_simp; ring
      linarith only [k,r])
  simpa only [add_zero,div_eq_mul_inv] using u

public theorem sphere (p : 0 < B) :
    (∑ i ∈ I, m i * (B/(B+x i)^2)) ≤ 1 := by
  have u := h.integrate (fun t ↦ B/(B+t)^2) (fun t ↦ -(B/(B+t))) (by
    intro a s t l b e
    have v : 0 < B+s := by positivity
    have z : 0 < B+(t+s) := by positivity
    have y : (B+(t+s)) * (B+s) ≤ (B+a)^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) v.le (by linarith)
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_left (by positivity) (mul_pos z v) y).trans ?_
    exact le_of_eq (by field_simp; ring))
  rw [add_zero,div_self p.ne'] at u
  have f := Finset.sum_nonneg h.1
  exact u.trans (by linarith [show 0 ≤ B/(B+∑ i ∈ I, m i) by positivity])

end RadialBound

end
end MandelbrotArea.Rigidity.Moving
