module

public import MandelbrotArea.PeriodicRepeated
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
# A uniform lower bound for averages of exact-period inverse squares

The derivative here is the full dynamical derivative, including every
iterate around a cycle. An orbit of period p contributes p terms.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm
variable {t u v : ℝ}

public lemma fast_row (s : Repelling c) (p : 0 < m)
    (b : squareMass c m ≤ m/4) : costRow c m ≤ 4*squareMass c m := by
  rw [costRow,squareMass,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro z h
  have r := repels s p (exact_fixed h)
  have d : 0 < (m:ℝ) := by exact_mod_cast p
  have a : (‖mulAt c z m‖⁻¹)^2 ≤ 1/4 :=
    le_of_mul_le_mul_left (by linarith only [(orbit_mass p h).trans b]) d
  have t := zero_lt_one.trans r
  have e : 2 ≤ ‖mulAt c z m‖ := by
    field_simp at a
    nlinarith
  have q : 0 < ‖mulAt c z m‖-1 := by linarith
  field_simp
  nlinarith

public lemma prefix_control {f g : ℕ → ℝ} (a : ∀ i, 0 ≤ g i)
    (b : ∀ᶠ i in atTop, f i ≤ t*g i) (p : 0 ≤ t) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, f i) ≤ A+t*∑ i ∈ Finset.range n, g i := by
  obtain ⟨N,d⟩ := eventually_atTop.mp b
  refine ⟨∑ i ∈ Finset.range N, f i,?_⟩
  filter_upwards [eventually_ge_atTop N] with n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add,Finset.sum_range_add,mul_add]
  gcongr
  refine le_add_of_nonneg_of_le (mul_nonneg p (Finset.sum_nonneg fun _ _ ↦ a _)) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ d _ (Nat.le_add_right _ _)

public lemma low_cost (s : Repelling c) (h : u ≤ 1/4)
    (b : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, squareMass c (i+1)) ≤ u*n) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ Finset.range n, ‖trace (j+1) c‖) ≤ A+4*u*n := by
  have v : ∀ᶠ i : ℕ in atTop, costRow c (i+1) ≤ 4*squareMass c (i+1) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually b] with i t
    apply fast_row s (Nat.succ_pos i)
    have y := Finset.single_le_sum (s:=Finset.range (i+1)) (f:=fun k ↦ squareMass c (k+1))
      (fun _ _ ↦ mass_nn _ _) (Finset.mem_range.mpr i.lt_succ_self)
    apply y.trans (t.trans ?_)
    change u * ((i+1:ℕ):ℝ) ≤ ((i+1:ℕ):ℝ) / 4
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ((i+1:ℕ):ℝ) by positivity)]
  obtain ⟨A,r⟩ := prefix_control (fun i ↦ mass_nn c (i+1)) v (by norm_num)
  refine ⟨A,?_⟩
  filter_upwards [b,r] with n t x
  linarith only [trace_cost s n,x,t]

public theorem pressure :
    ∃ u : ℝ, 0 < u ∧ ∀ c, InfiniteReturns c →
      ∃ᶠ n : ℕ in atTop, u*n < ∑ i ∈ Finset.range n, squareMass c (i+1) := by
  obtain ⟨t,p,d⟩ := absolute_means
  let u : ℝ := min (1/4) (t/8)
  have r : 4*u < t := by linarith [show u ≤ t/8 from min_le_right _ _]
  refine ⟨u,by unfold u; positivity,fun c s ↦ ?_⟩
  by_contra! b
  obtain ⟨A,k⟩ := low_cost (repelling s) (show u ≤ 1/4 from min_le_left _ _) b
  obtain ⟨N,y⟩ := exists_nat_gt (A / (t-4*u))
  obtain ⟨n,g,l,f⟩ := ((d c s).and_eventually (k.and (eventually_ge_atTop N))).exists
  have a : (N:ℝ) ≤ n := by exact_mod_cast f
  linarith only [g,l,(div_lt_iff₀ (sub_pos.mpr r)).mp (y.trans_le a)]

end
end MandelbrotArea.Periods.Susceptibility
