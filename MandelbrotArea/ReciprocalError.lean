module

public import MandelbrotArea.ReciprocalAbel
public import MandelbrotArea.SecantCoverage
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
# Quadratic displacement of an orbit from a superattracting center
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits Rigidity

@[expose] public def shift (a c z : ℂ) (i : ℕ) :=
  (stateAt c z i - critical i a) / dyn a i

public lemma next_shift (h : dyn a (i+1) ≠ 0) :
    shift a c z (i+1) = shift a c z i +
      (c-a)/dyn a (i+1) + coeff a i * shift a c z i ^ 2 := by
  have k := h
  rw [dyn_succ] at k
  have b := right_ne_zero_of_mul k
  have p := left_ne_zero_of_mul k
  have l := right_ne_zero_of_mul p
  rw [shift,shift,coeff,show critical (i+1) a = critical i a^2 + a from rfl,
    show stateAt c z (i+1) = stateAt c z i ^2 + c by rw [stateAt,iterate_succ_apply'];rfl,
    dyn_succ]
  field_simp
  ring

public theorem displace (h : dyn a n ≠ 0) :
    shift a c z n = z-c + (c-a) * signedSum a n +
      ∑ i ∈ Finset.range n, coeff a i * shift a c z i^2 := by
  induction n with
  | zero => simp [shift,stateAt,critical,dyn,signedSum,orbit]
  | succ n ih =>
    rw [next_shift h,Finset.sum_range_succ
      (fun j ↦ coeff a j * shift a c z j ^ 2),ih (Return.dyn_before h (Nat.le_succ _)),signedSum,signedSum,Finset.sum_range_succ
      (fun i ↦ (dyn a i)⁻¹) (n+1)]
    ring

@[expose] public def sqDisplacement (a c z : ℂ) (n i : ℕ) :=
  (dyn a n^2 * shift a c z i)^2

@[expose] public def term (a c z : ℂ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, coeff a i * sqDisplacement a c z n i) / dyn a n^2

public theorem displacement_formula (h : FirstHit a n) :
    (c-a) * centerDerivative a n = 2 * (dyn a n * stateAt c z n +
       dyn a n^2 * (c-z) - term a c z n) := by
  have b := h.regular
  have k := displace (c:=c) (z:=z) b
  rw [shift,h.hit,sub_zero,signedSum,← ratio_up_to b] at k
  have u : term a c z n = dyn a n^2 *
      ∑ i ∈ Finset.range n, coeff a i * shift a c z i^2 := by
    rw [term,div_eq_iff (pow_ne_zero _ b),Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold sqDisplacement
    ring
  rw [u,centerDerivative]
  field_simp at k
  linear_combination -2 * dyn a n * k

public theorem term_bound (h : FirstHit a n) :
    ‖term a c z n‖ ≤ 2 * variation (sqDisplacement a c z n) n := by
  have d := norm_pos_iff.mpr h.regular
  rw [term,norm_div,norm_pow,div_le_iff₀ (sq_pos_of_pos d),mul_right_comm]
  exact variation_one h _

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
