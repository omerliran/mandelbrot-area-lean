module

public import MandelbrotArea.PeriodicPotential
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
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Resolving a reciprocal derivative into simple poles

The same convolution evaluates at periodic points and along the critical
orbit. In particular the proof does not require either orbit to be dense.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public lemma nonreturn (s : Repelling c) (i : ℕ) : critical i c ≠ 0 := by
  intro h
  have d : (quad c)^[i+1] 0 = 0 := by rw [iterate_succ_apply]; simpa [quad,critical_eq] using h
  have b := repels s (Nat.succ_pos i) ((fixed_iff (Nat.succ_pos i)).mpr d)
  rw [step_multiplier,mul_zero,mul_zero,norm_zero] at b
  exact (by norm_num : ¬ (1:ℝ) < 0) b

public lemma resolvent (u : ∀ i, critical i c ≠ 0) (v : ∀ i ≤ n, (quad c)^[i] z ≠ 0) :
    (∑ i ∈ Finset.range (n+1), (dyn c (n-i))⁻¹ * potential c i z) =
      (mulAt c z (n+1))⁻¹ := by
  induction n generalizing z with
  | zero => simp [show dyn c 0 = 1 from rfl,potential_zero,mulAt,orbit]
  | succ n ih =>
    have p : z ≠ 0 := v 0 (Nat.zero_le _)
    have b : ∀ i ≤ n, (quad c)^[i] c ≠ 0 := fun i _ ↦ (critical_eq i c) ▸ u i
    have e : ∀ i ≤ n, (quad c)^[i] (quad c z) ≠ 0 := fun i h ↦ by
      rw [← iterate_succ_apply]
      exact v _ (Nat.succ_le_succ h)
    have d : (∑ i ∈ Finset.range (n+1),
        (dyn c (n+1-(i+1)))⁻¹ * potential c (i+1) z) =
        (∑ i ∈ Finset.range (n+1), ((dyn c (n-i))⁻¹ * potential c i (quad c z) -
          (dyn c (n-i))⁻¹ * potential c i c)) / (2*z) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i m ↦ ?_
      rw [potential_step u p (v (i+1) (Nat.succ_le_succ (Nat.le_of_lt_succ
        (Finset.mem_range.mp m)))),show n+1-(i+1)=n-i by omega,← mul_sub,← mul_div_assoc]
    rw [Finset.sum_range_succ',d,Finset.sum_sub_distrib,ih b,ih e,potential_zero,
      Nat.sub_zero,step_multiplier c z (n+1),mul_inv]
    change (_ - (dyn c (n+1))⁻¹)/(2*z) + _ = _
    ring

public lemma safe_point (s : Repelling c) (h : z ∈ fixed c (n+1)) :
    ∀ i ≤ n, (quad c)^[i] z ≠ 0 :=
  fun i v ↦ point_nonzero (norm_pos_iff.mp (zero_lt_one.trans (repels s (Nat.succ_pos n) h)))
    i (Nat.lt_succ_of_le v)

public lemma regular_forward (u : ∀ i, critical i c ≠ 0) (i j : ℕ) :
    (quad c)^[i] (critical j c) ≠ 0 := by
  rw [critical_eq,← iterate_add_apply,← critical_eq]
  exact u _

public lemma along_critical (u : ∀ i, critical i c ≠ 0) (n j : ℕ) :
    (∑ i ∈ Finset.range (n+1), (dyn c (n-i))⁻¹ * ((dyn c j)⁻¹ * potential c i (critical j c))) =
      (dyn c (n+j+1))⁻¹ := by
  simp_rw [mul_left_comm (dyn c _)⁻¹ (dyn c j)⁻¹]
  rw [← Finset.mul_sum,resolvent u (fun i _ ↦ regular_forward u i j)]
  have e : dyn c (n+j+1) = mulAt c (critical j c) (n+1) * dyn c j := by
    have d := (state c ((quad c)^[j] c) (n+1)).2.comp c (state c c j).2
    rw [← iterate_add,show n+1+j = n+j+1 by omega,← critical_eq] at d
    exact (state _ _ _).2.unique d
  rw [e,mul_inv,mul_comm]

end
end MandelbrotArea.Periods.Susceptibility
