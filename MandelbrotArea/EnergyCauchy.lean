module

public import MandelbrotArea.BasinEnergy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A Cauchy estimate for simultaneous motion

Testing a finite vector of analytic functions against its conjugate
derivative gives an estimate independent of the number of coordinates.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open scoped ComplexConjugate

variable {ι : Type} {s : Finset ι} {F : ι → ℂ → ℂ} {r B : ℝ}

public lemma simultaneous {a : ℂ} (k : ℕ) (h : 0 < r) (b : 0 ≤ B)
    (u : ∀ i ∈ s, AnalyticOnNhd ℂ (F i) (closedBall a r))
    (m : ∀ z ∈ sphere a r, (∑ i ∈ s, ‖F i z‖^2) ≤ B^2) :
    (∑ i ∈ s, ‖iteratedDeriv k (F i) a‖^2) ≤ ((k.factorial:ℝ)*B/r^k)^2 := by
  let A (i : ι) := iteratedDeriv k (F i) a
  let E := ∑ i ∈ s, ‖A i‖^2
  let w := fun i z ↦ conj (A i) * F i z
  let g := fun z ↦ ∑ i ∈ s, w i z
  have t : 0 ≤ E := by unfold E; positivity
  have d (i) (l : i ∈ s) (z) (j : z ∈ closedBall a r) :
      AnalyticAt ℂ (w i) z := analyticAt_const.mul (u i l z j)
  have e : iteratedDeriv k g a = (E:ℂ) := by
    unfold g E
    rw [iteratedDeriv_fun_sum (f := w)
      (fun i l ↦ (d i l a (mem_closedBall_self h.le)).contDiffAt)]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [w]
    rw [iteratedDeriv_const_mul_field,mul_comm]
    simpa only [Complex.normSq_eq_norm_sq,A,Complex.ofReal_pow] using Complex.mul_conj (A i)
  have bound (z) (l : z ∈ sphere a r) : ‖g z‖ ≤ Real.sqrt E * B := by
    apply le_of_sq_le_sq _ (by positivity)
    have y : ‖g z‖ ≤ ∑ i ∈ s, ‖A i‖*‖F i z‖ := by
      apply (norm_sum_le s fun i ↦ w i z).trans_eq
      exact Finset.sum_congr rfl fun i _ ↦ by simp [w]
    rw [mul_pow,Real.sq_sqrt t]
    exact (pow_le_pow_left₀ (norm_nonneg _) y _).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖A i‖) (fun i ↦ ‖F i z‖)).trans
        (mul_le_mul_of_nonneg_left (m z l) t))
  have diff : DiffContOnCl ℂ g (ball a r) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (DifferentiableAt.fun_sum
      (fun i l ↦ (d i l z (closure_ball_subset_closedBall hz)).differentiableAt)).differentiableWithinAt
  have q := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k h diff bound
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t] at q
  change E ≤ _
  rcases t.eq_or_lt with l | l
  · rw [← l]; exact sq_nonneg _
  have o : Real.sqrt E ≤ (k.factorial:ℝ)*B/r^k := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr l)
    rw [← sq,Real.sq_sqrt t]
    exact q.trans_eq (by ring)
  exact (Real.sq_sqrt t).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) o _)

end
end MandelbrotArea.Periods.ReturnJet
