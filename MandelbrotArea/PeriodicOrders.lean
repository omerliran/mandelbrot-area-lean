module

public import MandelbrotArea.PeriodicCopies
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
# Counting a periodic orbit once at its first period
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


@[expose] public def exactPoints (c : ℂ) (m : ℕ) :=
  (fixed c m).filter (fun z ↦ minimalPeriod (quad c) z = m)

public lemma exact_iff (p : 0 < m) :
    z ∈ exactPoints c m ↔ minimalPeriod (quad c) z = m := by
  rw [exactPoints,Finset.mem_filter,fixed_iff p]
  exact ⟨fun t ↦ t.2,fun t ↦ ⟨by rw [← t]; exact (isPeriodicPt_minimalPeriod _ _).eq,t⟩⟩

public lemma exact_fixed (v : z ∈ exactPoints c m) : z ∈ fixed c m :=
  (Finset.mem_filter.mp v).1

@[expose] public def squareMass (c : ℂ) (m : ℕ) :=
  ∑ z ∈ exactPoints c m, (‖mulAt c z m‖⁻¹)^2

public lemma mass_nn (c : ℂ) (n : ℕ) : 0 ≤ squareMass c n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public theorem orbit_mass (p : 0 < m) (v : z ∈ exactPoints c m) :
    m * (‖mulAt c z m‖⁻¹)^2 ≤ squareMass c m := by
  have h : IsPeriodicPt (quad c) m z := (fixed_iff p).mp (exact_fixed v)
  have t := (exact_iff p).mp v
  have s : (Finset.range m).image (point c z) ⊆ exactPoints c m := by
    intro y a
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    exact (exact_iff p).mpr ((minimalPeriod_apply_iterate (mk_mem_periodicPts p h) i).trans t)
  have k : InjOn (point c z) ↑(Finset.range m) := by
    rw [Finset.coe_range,← t]
    exact iterate_injOn_Iio_minimalPeriod
  have d := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun w ↦ (‖mulAt c w m‖⁻¹)^2)
    s (fun _ _ _ ↦ sq_nonneg _)
  simpa only [squareMass,Finset.sum_image k,NeutralCycle.weight_turn p (show point c z m = z from h),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] using d

public theorem regroup (c : ℂ) (n : ℕ) (F : ℕ → ℂ → ℝ) :
    (∑ j ∈ Finset.range n, ∑ z ∈ fixed c (j+1), F j z) =
    ∑ i ∈ Finset.range n, ∑ z ∈ exactPoints c (i+1),
      ∑ j ∈ Finset.range n, if z ∈ fixed c (j+1) then F j z else 0 := by
  have v (j) (m : j ∈ Finset.range n) :
      (∑ z ∈ fixed c (j+1), F j z) =
      ∑ i ∈ Finset.range n, ∑ z ∈ exactPoints c (i+1),
        if z ∈ fixed c (j+1) then F j z else 0 := by
    let g := fun z ↦ minimalPeriod (quad c) z - 1
    have t : ∀ z ∈ fixed c (j+1), g z ∈ Finset.range n := by
      intro z u
      have a : IsPeriodicPt (quad c) (j+1) z := (fixed_iff (Nat.succ_pos _)).mp u
      have l := a.minimalPeriod_le (Nat.succ_pos _)
      have b := Finset.mem_range.mp m
      exact Finset.mem_range.mpr (by unfold g; omega)
    rw [← Finset.sum_fiberwise_of_maps_to t]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext z
    rw [Finset.mem_filter,Finset.mem_filter,exact_iff (Nat.succ_pos _),and_comm]
    apply and_congr_left
    intro h
    have a : IsPeriodicPt (quad c) (j+1) z := (fixed_iff (Nat.succ_pos _)).mp h
    have l := a.minimalPeriod_pos (Nat.succ_pos _)
    unfold g
    omega
  rw [Finset.sum_congr rfl v,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end
end MandelbrotArea.Periods.Susceptibility
