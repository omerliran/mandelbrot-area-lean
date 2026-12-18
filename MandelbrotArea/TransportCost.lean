module

public import MandelbrotArea.ReciprocalScale
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A cost retaining cancellation in signed prefixes
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

@[expose] public def weight (a : ℂ) (i : ℕ) := ‖dyn a i‖⁻¹

/-- The sum excludes the next step i. -/
@[expose] public def partialSum (a : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, (dyn a j)⁻¹

@[expose] public def cost (a : ℂ) (S : ℝ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, weight a j * (‖partialSum a j‖ + 3*weight a j + S)

public lemma partialSum_step : partialSum a (i+1) = partialSum a i + (dyn a i)⁻¹ :=
  Finset.sum_range_succ _ _

public lemma cost_step : cost a S (i+1) = cost a S i +
    weight a i * (‖partialSum a i‖ + 3*weight a i + S) :=
  Finset.sum_range_succ _ _

public lemma weight_nonneg (a : ℂ) (i : ℕ) : 0 ≤ weight a i := by
  unfold weight;positivity

public lemma weight_pos (h : dyn a n ≠ 0) (b : i ≤ n) : 0 < weight a i :=
  inv_pos.mpr (norm_pos_iff.mpr (Return.dyn_before h b))

public lemma cost_mono (a : ℂ) (p : 0 ≤ S) : Monotone (cost a S) :=
  monotone_nat_of_le_succ fun i ↦ by
    have := weight_nonneg a i
    rw [cost_step]
    exact le_add_of_nonneg_right (by positivity)

public lemma partialSum_le (p : i ≤ n+1) : ‖partialSum a i‖ ≤ weights a n :=
  (norm_sum_le _ _).trans (by
    simp only [norm_inv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono p) (fun k _ _ ↦ weight_nonneg a k))

public lemma add_weight (p : i ≤ n) :
    ‖partialSum a i‖ + weight a i ≤ weights a n := by
  have h := norm_sum_le (Finset.range i) (fun j ↦ (dyn a j)⁻¹)
  simp only [norm_inv] at h
  refine le_trans ?_ (weights_mono a p)
  rw [weights,Finset.sum_range_succ]
  exact add_le_add h le_rfl

public lemma lower_cost (a : ℂ) (n : ℕ) (S : ℝ) :
    weights a n*S ≤ cost a S (n+1) := by
  unfold weights cost
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have p := weight_nonneg a i
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) p

public lemma upper_cost (u : S ≤ weights a n) :
    cost a S (n+1) ≤ 4*(weights a n)^2 := by
  rw [show 4*(weights a n)^2 = weights a n * (4*weights a n) by ring]
  nth_rw 1 [weights]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg a i)
  linarith only [u,add_weight (a:=a) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    norm_nonneg (partialSum a i)]

public structure Light (a : ℂ) (n : ℕ) (T S : ℝ) : Prop where
  delta : 0 < T
  slope : 0 < S
  upper : S ≤ weights a n
  small : 160*T*cost a S (n+1) ≤ S

namespace Light
variable (h : Light a n T S)
include h

public lemma total : T*weights a n ≤ 1/160 := by
  apply (mul_le_mul_iff_left₀ h.slope).mp
  have u := h.delta
  linarith only [h.small,mul_le_mul_of_nonneg_left (lower_cost a n S) u.le]

public lemma error (p : i ≤ n+1) :
    18*T^2*cost a S i ≤ T*S/8 := by
  have u := h.delta
  have j := mul_le_mul_of_nonneg_left (cost_mono a h.slope.le p)
    (show 0 ≤ 160*T by positivity)
  linarith only [mul_le_mul_of_nonneg_left (j.trans h.small) u.le,mul_pos u h.slope]

end Light

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
