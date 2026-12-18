module

public import MandelbrotArea.PowerDivisors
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The inverse multiplier trace at exact period

The coefficient on the right is taken at zero multiplier, one term
for each component of the specified period. Repetitions appear only
in the coefficient index.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public theorem exact_kernel (s : Repelling c) (d : m ∣ n+1) :
    exactPower m ((n+1)/m) c =
      ∑ a ∈ exactCenters m, kernel n a (fun z ↦ (c-z)⁻¹) := by
  refine divisor_unique (F:=fun i ↦ exactPower i ((n+1)/i) c)
    (G:=fun i ↦ ∑ a ∈ exactCenters i, kernel n a (fun z ↦ (c-z)⁻¹))
    (Nat.succ_pos n) ?_ d
  intro j u
  have p := Nat.pos_of_dvd_of_pos u (Nat.succ_pos n)
  have l := Nat.mul_div_cancel' u
  have v : 0 < (n+1)/j := by
    by_contra! b
    rw [Nat.eq_zero_of_le_zero b,mul_zero] at l
    omega
  have a := power_formula p v l (permitted s p)
  rw [decompose_power p,l,decompose_centers p] at a
  exact a

public theorem exact_trace (s : Repelling c) (p : 0 < m) (k : ℕ) :
    (∑ z ∈ exactPoints c m, (mulAt c z m)⁻¹ ^ (k+1)) =
      m * ∑ a ∈ exactCenters m, coeff (fun w ↦
        (c-(inverseBranch a).g w)⁻¹ * deriv (inverseBranch a).g w) k := by
  have y : 0 < m*(k+1) := Nat.mul_pos p (Nat.succ_pos k)
  have u := exact_kernel (n:=m*(k+1)-1) s
    (show m ∣ m*(k+1)-1+1 by rw [Nat.sub_add_cancel y]; exact dvd_mul_right _ _)
  rw [Nat.sub_add_cancel y,Nat.mul_div_cancel_left _ p] at u
  rw [Finset.mul_sum]
  refine u.trans (Finset.sum_congr rfl ?_)
  intro a h
  rw [kernel,exactCenter_iff.mp h,Nat.sub_add_cancel y,
    Nat.mul_div_cancel_left _ p,Nat.add_sub_cancel]

public lemma traced_periods (s : Repelling c) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ a ∈ (roots n).filter (fun a : ↑centers ↦ P (duration a)),
      kernel n a (fun z ↦ (c-z)⁻¹)) =
      ∑ m ∈ (n+1).divisors.filter P, exactPower m ((n+1)/m) c := by
  rw [Finset.sum_filter,Finset.sum_filter]
  have h := decompose_centers (Nat.succ_pos n) (fun a : ↑centers ↦
    if P (duration a) then kernel n a (fun z ↦ (c-z)⁻¹) else 0)
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i l
  rw [exact_kernel s (Nat.dvd_of_mem_divisors l)]
  split_ifs with b
  · exact Finset.sum_congr rfl fun a u ↦ ite_eq_left (by rwa [exactCenter_iff.mp u])
  exact Finset.sum_eq_zero fun a u ↦ ite_eq_right (by rwa [exactCenter_iff.mp u])

end
end MandelbrotArea.Periods.Susceptibility
