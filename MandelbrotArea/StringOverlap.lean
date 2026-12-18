module

public import MandelbrotArea.StringContact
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
# The cost of every earlier disk close to one specified later disk

At most half of the square of the later conformal radius suffices.
The total is over all the earlier close approaches together.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

open Recurrence

public lemma triple_sum {f : ℕ → ℝ} (a : ∀ i ∈ I, 0 ≤ f i)
    (h : ∀ i ∈ I, ∀ j ∈ I, i < j → 3 * f i ≤ f j) (u : ∀ i ∈ I, 3 * f i ≤ A) :
    8 * ∑ i ∈ I, (f i)^2 ≤ A^2 := by
  induction I using Finset.induction_on_max generalizing A with
  | empty => simp [sq_nonneg A]
  | insert j I b ih =>
    have t := Finset.mem_insert_self j I
    have d : I ⊆ insert j I := Finset.subset_insert _ _
    have m := ih (fun _ x ↦ a _ (d x)) (fun _ x _ y ↦ h _ (d x) _ (d y))
      (fun i l ↦ h i (d l) j t (b _ l))
    have p := pow_le_pow_left₀ (mul_nonneg (by norm_num) (a _ t)) (u j t) 2
    rw [Finset.sum_insert (fun x ↦ (b j x).false)]
    linarith only [m,p]

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

public theorem overlap (q : clearance c n (scale G n)) (b : j ≤ n)
    (l : ∀ i ∈ I, i < j) (d : ∀ i ∈ I, contact G i j) :
    2 * (∑ i ∈ I, scale G i ^ 2) ≤ scale G j ^ 2 := by
  let f i := scale G (i+(n-j))
  have p := h.positive le_rfl
  have z (i) (m : i ∈ I) := (h.shift (d i m) (l i m).le b).1
  have r (i) (m : i ∈ I) : i+(n-j) < n := by have := l i m; omega
  have s : 8 * ∑ i ∈ I, f i ^ 2 ≤ scale G n ^ 2 := by
    exact triple_sum (fun i m ↦ (h.positive (r i m).le).le)
      (fun i v k w e ↦ h.near q p (Nat.add_lt_add_right e _) (r k w).le (z i v) (z k w))
      (fun i m ↦ h.near q p (r i m) le_rfl (z i m) (by rw [h.final,norm_zero]; positivity))
  have o : (∑ i ∈ I, scale G i ^ 2) * scale G n ^ 2 ≤
      (2*scale G j)^2 * ∑ i ∈ I, f i ^ 2 := by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i m
    rw [← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (h.positive ((l i m).le.trans b)).le p.le)
      (h.shift (d i m) (l i m).le b).2 _
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos p)).mp
  linarith only [o,mul_le_mul_of_nonneg_left s (sq_nonneg (scale G j))]

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
