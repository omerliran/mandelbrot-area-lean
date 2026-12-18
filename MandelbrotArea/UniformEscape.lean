module

public import MandelbrotArea.TargetFreeDisk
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Escaping critical values dominate every short divisor

For all sufficiently long iterates this comparison is uniform over
all shorter critical values through half the length.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

public lemma large_step {D : ℝ} (u : D+‖z‖+1 < ‖critical n z‖) (p : 0 ≤ D) :
    ‖critical n z‖ * D < ‖critical (n+1) z‖ := by
  have h := norm_sub_norm_le (critical n z ^ 2) (-z)
  rw [sub_neg_eq_add, norm_pow, norm_neg] at h
  rw [critical]
  nlinarith [norm_nonneg z]

public lemma large_steps (i : ℕ)
    (u : ∀ n ≥ i, Real.exp 40 + ‖z‖ + 1 < ‖critical n z‖)
    (v : i ≤ n) (k : ℕ) :
    ‖critical n z‖ * Real.exp ((k:ℝ)*40) ≤ ‖critical (n+k) z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,← mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans
      (large_step (u _ (by omega)) (Real.exp_pos _).le).le

public theorem escape_dominates (e : z ∉ M) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 2*n < N →
      ‖critical n z‖ * Real.exp (33+12*(n:ℝ)) < ‖critical N z‖ := by
  obtain ⟨i,u⟩ := eventually_atTop.mp ((escape_large e).eventually
    (eventually_gt_atTop (Real.exp 40 + ‖z‖ + 1)))
  have y : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Iio i,
      ‖critical n z‖ * Real.exp (33+12*(n:ℝ)) < ‖critical N z‖ :=
    (eventually_all_finite (finite_Iio i)).mpr fun _ _ ↦
      (escape_large e).eventually (eventually_gt_atTop _)
  filter_upwards [y] with N d n h
  rcases lt_or_ge n i with l|l
  · exact d n l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ N)
  have p : 0 < ‖critical n z‖ := lt_trans (by positivity) (u _ l)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) p)
    (large_steps i u l j)
  have w : (n:ℝ)+1 ≤ j := by exact_mod_cast (show n+1 ≤ j by omega)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end
end MandelbrotArea.Periods.ReturnRatio
