module

public import MandelbrotArea.TreeInverseRegular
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
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# All poles on the preimage side are simple, even after arbitrarily many returns
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

public lemma inverse_rec (v : constantCoeff F = 1) (i : ℕ) :
    cf i F⁻¹ = cf i (1 : PowerSeries ℂ) -
      ∑ j ∈ Finset.range i, cf j F⁻¹ * cf (i-j) F := by
  have e := congrArg (cf i) (PowerSeries.inv_mul_cancel F (by rw [v]; exact one_ne_zero))
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Nat.sub_self,coeff_zero_eq_constantCoeff,v,mul_one] at e
  exact eq_sub_of_add_eq (by rw [add_comm]; exact e)

public lemma fill_inverse {U : ℂ → PowerSeries ℂ}
    (v : ∀ w, constantCoeff (U w) = 1) (d : constantCoeff F = 1)
    (s : ∀ i, Fills (fun w ↦ cf i (U w)) (cf i F)) (i : ℕ) :
    Fills (fun w ↦ cf i (U w)⁻¹) (cf i F⁻¹) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    conv => arg 1; ext w; rw [inverse_rec (v w)]
    rw [inverse_rec d]
    exact (filled_const _).sub (Fills.sum (u:=fun j w ↦ cf j (U w)⁻¹ * cf (i-j) (U w))
      (v:=fun j ↦ cf j F⁻¹ * cf (i-j) F) _
      (fun j t ↦ (ih j (Finset.mem_range.mp t)).mul (s _)))

/-- This is the series (1-X^p) / ((1-X^p/2) A) for the finite
inverse derivative polynomial A at the center. -/
@[expose] public def treeKernel (a : ℂ) (p : ℕ) := (centerFactor a p)⁻¹

public lemma kernel_eqn (a : ℂ) (p : 0 < q) :
    treeKernel a q * (series a * remove q 2) = remove q 1 := by
  rw [← clears _ p,treeKernel,← mul_assoc,PowerSeries.inv_mul_cancel _
    (by rw [factor_start _ p]; exact one_ne_zero),one_mul]

public lemma cancel_inverse (F : PowerSeries ℂ) (p : 0 < q) (w : ℂ) :
    F⁻¹ = (F * remove q w)⁻¹ * remove q w := by
  rw [PowerSeries.mul_inv_rev,mul_comm _ F⁻¹,mul_assoc,PowerSeries.inv_mul_cancel _
    (by rw [remove_constant p]; exact one_ne_zero),mul_one]

public theorem simple_principal (b : Branch a n 1) (s : ∀ j < n, critical j a ≠ 0) (i : ℕ) :
    Fills (fun w ↦ w * treeMass (i+(n+1)) (b.g w)) (- cf i (treeKernel a (n+1))) := by
  let U := fun w ↦ series (b.g w) * remove (n+1) w
  have v : ∀ w, constantCoeff (U w) = 1 := fun w ↦ by
    unfold U
    rw [map_mul,series_start,remove_constant (Nat.succ_pos _),one_mul]
  have e := fill_inverse v (factor_start a (Nat.succ_pos n)) (regularized b s)
  have h := ((fills (show AnalyticAt ℂ (fun w ↦ w) 0 from analyticAt_id)).mul
    (e (i+(n+1)))).sub (e i)
  simp only [zero_mul,zero_sub] at h
  apply h.congr
  filter_upwards [self_mem_nhdsWithin] with w d
  have q : w ≠ 0 := d
  rw [treeMass,cancel_inverse _ (Nat.succ_pos n) w,remove_step,mul_sub,mul_div_cancel₀ _ q]

end
end MandelbrotArea.Periods.Susceptibility
