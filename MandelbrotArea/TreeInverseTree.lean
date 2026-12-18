module

public import MandelbrotArea.CriticalTrace
public import MandelbrotArea.PeriodicResolvent
import Mathlib.Analysis.Complex.SqrtDeriv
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
# The reciprocal series and the signed sum on the full preimage tree
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

/-- Square in ℂ before summing. Each distinct preimage is counted once. -/
@[expose] public def inverseSquareSum (c : ℂ) (n : ℕ) :=
  ∑ z ∈ tree c n, ((mulAt c z n)^2)⁻¹

public lemma tree_start (c : ℂ) : inverseSquareSum c 0 = 1 := by
  simp [inverseSquareSum,tree,mulAt,orbit]

public lemma sum_at_lift (u : a ≠ c) (n : ℕ) :
    ∑ z ∈ lifts c a, ((mulAt c z (n+1))^2)⁻¹ =
      -(residueAt c n a * (c-a)⁻¹) := by
  let y := Complex.sqrt (a-c)
  have e : y^2 = a-c := by unfold y; rw [Complex.sqrt,Complex.cpow_ofNat_inv_pow]
  have b : y ≠ -y := by
    intro h
    have z : y = 0 := by linear_combination h/2
    rw [z,zero_pow (by decide : 2 ≠ 0)] at e
    exact (sub_ne_zero.mpr u) e.symm
  have q : ∀ z ∈ lifts c a, ((mulAt c z (n+1))^2)⁻¹ =
      2*(residueAt c n a * (4*(a-c))⁻¹) := by
    intro z h
    rw [← lift_weight h,residueAt,mul_inv]
    ring
  rw [Finset.sum_congr rfl q]
  change (∑ _ ∈ ({y,-y} : Finset ℂ), _) = _
  rw [Finset.sum_pair b,mul_inv,← neg_sub c a,inv_neg]
  ring

public lemma tree_step (u : ∀ i, critical i c ≠ 0) (n : ℕ) :
    inverseSquareSum c (n+1) = -potential c n c := by
  rw [inverseSquareSum,split_tree,potential,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ m ↦ sum_at_lift (landing_regular u m 0).symm n

public theorem tree_inverse (u : ∀ i, critical i c ≠ 0) :
    PowerSeries.mk (inverseSquareSum c) = (series c)⁻¹ := by
  let R := PowerSeries.mk (inverseSquareSum c)
  have e : R * series c = 1 := by
    apply PowerSeries.ext
    rintro (_|n)
    · rw [coeff_zero_eq_constantCoeff,map_mul,series_start,map_one]
      simp [R,tree_start]
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ',coeff_one,ite_eq_right (Nat.succ_ne_zero _)]
    simp only [R,series,PowerSeries.coeff_mk,tree_start,tree_step u,reciprocal,
      Nat.succ_sub_succ_eq_sub,Nat.sub_zero,one_mul,neg_mul,Finset.sum_neg_distrib]
    simp_rw [mul_comm (potential c _ c)]
    rw [resolvent u (z:=c) (fun i _ ↦ (critical_eq i c) ▸ u i)]
    exact neg_add_cancel _
  have d := PowerSeries.inv_mul_cancel (series c) (by rw [series_start]; exact one_ne_zero)
  calc
    R = R * ((series c)⁻¹ * series c) := by rw [d,mul_one]
    _ = (series c)⁻¹ := by rw [mul_comm _ (series c),← mul_assoc,e,one_mul]

/-- A rational continuation of the signed mass. At a center only the
punctured germ is used, since the preimages there cease to be simple. -/
@[expose] public def treeMass (n : ℕ) (c : ℂ) := cf n (series c)⁻¹

public theorem treeMass_eq (u : ∀ i, critical i c ≠ 0) (n : ℕ) :
    treeMass n c = ∑ z ∈ tree c n, ((mulAt c z n)^2)⁻¹ := by
  rw [treeMass,← tree_inverse u,PowerSeries.coeff_mk,inverseSquareSum]

end
end MandelbrotArea.Periods.Susceptibility
