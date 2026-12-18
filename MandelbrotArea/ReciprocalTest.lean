module

public import MandelbrotArea.ReciprocalRound
public import MandelbrotArea.CriticalCoverage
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
# A Newton estimate without logarithmic loss
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits Renorm.RealBounds

/-- A finite test for cancellation in the quadratic moment. -/
@[expose] public def Sector (a : ℂ) (n : ℕ) (A : ℝ) : Prop :=
  (∑ i ∈ Finset.range n, ‖coeff a i‖^2) ≤ A * ‖moment a 2 n‖

public lemma real_sector (x : ℝ) (n : ℕ) : Sector x n 1 := by
  rw [Sector,real_moment,one_mul]

public lemma square_moment (h : Isolated a n R) (u : 0 ≤ A) (s : Sector a n A) :
    (∑ i ∈ Finset.range n, ‖coeff a i‖^2) * R^2 ≤ A * ‖dyn a n‖^2 := by
  apply (mul_le_mul_of_nonneg_right s (sq_nonneg R)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (round_moments h).2 u

public lemma motion (d : dyn a n ≠ 0) (b : signedSum a n ≠ 0) (e : critical n a ≠ 0) :
    Return.errorSum a (Return.radius a n) (Return.width a n) n * ‖dyn a n‖ =
      ‖critical n a‖ * ∑ i ∈ Finset.range n, ‖coeff a i‖ * response a n i ^ 2 := by
  rw [Return.errorSum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i m ↦ ?_
  have l := Finset.mem_range.mp m
  have v := norm_pos_iff.mpr (Return.dyn_before d l.le)
  have k := norm_pos_iff.mpr e
  have r := norm_pos_iff.mpr d
  have t : 0 < ‖critical i a‖ := by
    apply norm_pos_iff.mpr
    intro x
    apply Return.dyn_before d l
    rw [dyn_succ,x,mul_zero,zero_mul]
  rw [Return.increment,step_size d b l.le,Return.scale_succ,coeff,norm_div,norm_mul,Complex.norm_two]
  unfold Return.scale Return.width
  field_simp

public theorem factored_test (h : Isolated a n R) (f g : ℕ → ℝ)
    (j : ∀ i < n, ‖coeff a i‖ * response a n i ^ 2 = f i * g i)
    (s : (∑ i ∈ Finset.range n, f i^2) * R^2 ≤ A * ‖dyn a n‖^2)
    (b : signedSum a n ≠ 0) (e : critical n a ≠ 0)
    (t : A*‖critical n a‖^2 * (∑ i ∈ Finset.range n, g i^2) < R^2) : Return.Pass a n := by
  have v := norm_pos_iff.mpr h.nonzero
  have w := norm_pos_iff.mpr e
  have d := signedSum_regular h.nonzero b
  refine ⟨by unfold Return.radius;positivity,by unfold Return.width;positivity,h.nonzero,?_⟩
  let I := Finset.range n
  have y : ∑ i ∈ Finset.range n, ‖coeff a i‖ * response a n i ^ 2 =
      ∑ i ∈ I, f i*g i :=
    Finset.sum_congr rfl fun i l ↦ j _ (Finset.mem_range.mp l)
  have z : (∑ i ∈ I, f i*g i)^2 * R^2 ≤ (A * ‖dyn a n‖^2)*(∑ i ∈ I, g i^2) := by
    refine (mul_le_mul_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq I f g)
      (sq_nonneg R)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right s
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have p := h.pos
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < ‖dyn a n‖)).mp
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [motion h.nonzero b e,y,mul_pow,one_mul]
  unfold I at z ⊢
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos p)).mp
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg ‖critical n a‖),
    mul_lt_mul_of_pos_right t (sq_pos_of_pos v)]

public theorem energy_test (h : Isolated a n R)
    (s : (∑ i ∈ Finset.range n, ‖coeff a i‖^2) * R^2 ≤ A * ‖dyn a n‖^2)
    (b : signedSum a n ≠ 0) (e : critical n a ≠ 0)
    (t : A*‖critical n a‖^2 * fourth a n < R^2) : Return.Pass a n := by
  refine factored_test h (fun i ↦ ‖coeff a i‖) (fun i ↦ response a n i^2)
    (fun _ _ ↦ rfl) s b e ?_
  simpa only [← pow_mul, show (2:ℕ)*2 = 4 by decide] using
    (show A*‖critical n a‖^2 * (∑ i ∈ Finset.range n, response a n i^4) < R^2 from t)

public theorem sector_test (h : Isolated a n R) (u : 0 ≤ A) (s : Sector a n A)
    (b : signedSum a n ≠ 0) (e : critical n a ≠ 0)
    (t : A*‖critical n a‖^2 * fourth a n < R^2) : Return.Pass a n :=
  energy_test h (square_moment h u s) b e t

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
