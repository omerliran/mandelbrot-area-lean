module

public import MandelbrotArea.PerturbMixed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Convergence of an affine recurrence with summable changes
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {X Y A B : ℕ → ℂ} {P Q : ℂ → ℂ}

public lemma majorize (h : ∀ n, Y (n+1) - Y n = A n * Y n + B n) (n : ℕ) :
    1+‖Y n‖ ≤ (1+‖Y 0‖) * Real.exp (∑ i ∈ Finset.range n, (‖A i‖+‖B i‖)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Real.exp_add,← mul_assoc]
    refine le_trans ?_ (mul_le_mul ih (Real.add_one_le_exp _)
      (by positivity) (by positivity))
    have j := norm_le_norm_sub_add (Y (n+1)) (Y n)
    rw [h] at j
    have m := norm_add_le (A n * Y n) (B n)
    rw [norm_mul] at m
    linarith only [j,m,norm_nonneg (A n),mul_nonneg (norm_nonneg (Y n)) (norm_nonneg (B n))]

public lemma recurrence (h : ∀ n, Y (n+1) - Y n = A n * Y n + B n)
    (a : Summable (fun n ↦ ‖A n‖)) (b : Summable (fun n ↦ ‖B n‖)) :
    ∃ v, Tendsto Y atTop (𝓝 v) := by
  let g := fun n ↦ ‖A n‖ + ‖B n‖
  have t : Summable g := a.add b
  let K := (1+‖Y 0‖) * Real.exp (∑' i, g i)
  have u (n : ℕ) : ‖Y n‖ ≤ K := by
    have d : (∑ i ∈ Finset.range n, g i) ≤ ∑' i, g i :=
      t.sum_le_tsum _ (fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (le_add_of_nonneg_left zero_le_one).trans ((majorize h n).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr d) (by positivity)))
  refine cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable (fun n ↦ ‖A n‖ * K + ‖B n‖) ?_ ((a.mul_right K).add b))
  intro n
  rw [dist_comm,dist_eq_norm,h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (u _) (norm_nonneg _)) _

public lemma summable_change (q : AnalyticAt ℂ P 0) (z : P 0 = 0)
    (t : Tendsto X atTop (𝓝 0)) (p : r < 1)
    (d : ∀ᶠ n in atTop, ‖X (n+1)‖ ≤ r*‖X n‖) : Summable (fun n ↦ ‖P (X n)‖) := by
  have b := ((q.differentiableAt.isBigO_sub).comp_tendsto t).norm_norm
  simp only [comp_def,z,sub_zero] at b
  have h : Summable X := summable_of_ratio_norm_eventually_le (f:=X) p d
  have k : Summable (fun n ↦ ‖X n‖) := summable_norm_iff.mpr h
  apply summable_of_isBigO k
  rw [Nat.cofinite_eq_atTop]
  exact b

public lemma increment (a : AnalyticAt ℂ P 0) (b : AnalyticAt ℂ Q 0)
    (v : P 0 = 0) (w : Q 0 = 0) (t : Tendsto X atTop (𝓝 0))
    (p : r < 1) (d : ∀ᶠ n in atTop, ‖X (n+1)‖ ≤ r*‖X n‖)
    (e : ∀ᶠ n in atTop, Y (n+1) - Y n = P (X n)*Y n + Q (X n)) :
    ∃ u, Tendsto Y atTop (𝓝 u) := by
  obtain ⟨N,h⟩ := eventually_atTop.mp e
  have g (n) : Y (n+1+N) - Y (n+N) = P (X (n+N))*Y (n+N) + Q (X (n+N)) := by
    rw [show n+1+N = n+N+1 by omega]
    exact h _ (Nat.le_add_left _ _)
  obtain ⟨u,s⟩ := recurrence (Y:=fun n ↦ Y (n+N))
    (A:=fun n ↦ P (X (n+N))) (B:=fun n ↦ Q (X (n+N))) g
    ((summable_nat_add_iff N).mpr (summable_change a v t p d))
    ((summable_nat_add_iff N).mpr (summable_change b w t p d))
  exact ⟨u,(tendsto_add_atTop_iff_nat N).mp s⟩

end
end MandelbrotArea.Periods.Perturbation
