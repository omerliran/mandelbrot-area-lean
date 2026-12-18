module

public import MandelbrotArea.PowerFormula
public import MandelbrotArea.PeriodicOrders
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
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separating out the repetitions

Both the fixed point sum and the parameter sum admit the same
divisor decomposition. Exact periods can be recovered without
introducing signs in the formula.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def exactCenters (m : ℕ) :=
  (roots (m-1)).filter (fun a : ↑centers ↦ duration a = m)

public lemma exactCenter_iff {a : ↑centers} : a ∈ exactCenters m ↔ duration a = m := by
  rw [exactCenters,Finset.mem_filter]
  refine ⟨fun h ↦ h.2,fun h ↦ ⟨?_,h⟩⟩
  rw [← h,cycle,Nat.add_sub_cancel,root_iff,cycle]

@[expose] public def exactPower (m k : ℕ) (c : ℂ) :=
  ∑ z ∈ exactPoints c m, (mulAt c z m)⁻¹ ^ k

public lemma divisor_pos (t : i ∈ m.divisors) : 0 < i :=
  Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors t) (Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mem_divisors t))

public lemma decompose_centers {A : Type*} [AddCommMonoid A] (p : 0 < m)
    (F : ↑centers → A) :
    (∑ a ∈ roots (m-1), F a) = ∑ i ∈ m.divisors, ∑ a ∈ exactCenters i, F a := by
  have h : ∀ a ∈ roots (m-1), duration a ∈ m.divisors :=
    fun _ t ↦ Nat.mem_divisors.mpr ⟨(root_div p).mp t,p.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro i t
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  rw [Finset.mem_filter,exactCenter_iff,root_div p]
  exact and_iff_right_of_imp fun e ↦ e.symm ▸ Nat.dvd_of_mem_divisors t

public lemma decompose_points {A : Type*} [AddCommMonoid A] (p : 0 < m) (F : ℂ → A) :
    (∑ z ∈ fixed c m, F z) = ∑ i ∈ m.divisors, ∑ z ∈ exactPoints c i, F z := by
  have h : ∀ z ∈ fixed c m, minimalPeriod (quad c) z ∈ m.divisors :=
    fun z t ↦ Nat.mem_divisors.mpr
      ⟨(show IsPeriodicPt (quad c) m z from (fixed_iff p).mp t).minimalPeriod_dvd,p.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro i t
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z
  rw [Finset.mem_filter,exact_iff (divisor_pos t)]
  exact and_iff_right_of_imp fun e ↦
    fixed_inclusion (divisor_pos t) (Nat.dvd_of_mem_divisors t) p
      (exact_fixed ((exact_iff (divisor_pos t)).mpr e))

public theorem decompose_power (p : 0 < m) (c : ℂ) (k : ℕ) :
    powerTrace m k c = ∑ i ∈ m.divisors, exactPower i (m*k/i) c := by
  rw [powerTrace,decompose_points p]
  apply Finset.sum_congr rfl
  intro i t
  have d := Nat.dvd_of_mem_divisors t
  refine Finset.sum_congr rfl ?_
  intro z u
  have a : point c z i = z := (fixed_iff (divisor_pos t)).mp (exact_fixed u)
  have b : mulAt c z m = mulAt c z i ^ (m/i) := by
    rw [← NeutralCycle.weight_pow a,Nat.mul_div_cancel' d]
  have l : m*k/i = m/i*k := by
    apply Nat.eq_of_mul_eq_mul_left (divisor_pos t)
    rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_left d k),← mul_assoc,Nat.mul_div_cancel' d]
  rw [b,l,pow_mul,inv_pow,inv_pow,inv_pow]

public lemma divisor_unique {A : Type*} [AddCommGroup A] {F G : ℕ → A}
    (p : 0 < n) (h : ∀ j, j ∣ n → (∑ i ∈ j.divisors, F i) = ∑ i ∈ j.divisors, G i)
    (d : m ∣ n) : F m = G m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have y := Nat.pos_of_dvd_of_pos d p
    have v := Nat.mem_divisors_self m y.ne'
    have e := h m d
    have t : ∀ i ∈ m.divisors.erase m, F i = G i := by
      intro i r
      obtain ⟨l,g⟩ := Finset.mem_erase.mp r
      have a := Nat.dvd_of_mem_divisors g
      exact ih i (lt_of_le_of_ne (Nat.le_of_dvd y a) l) (a.trans d)
    rw [← Finset.add_sum_erase _ F v,← Finset.add_sum_erase _ G v,Finset.sum_congr rfl t] at e
    exact add_right_cancel e

end
end MandelbrotArea.Periods.Susceptibility
