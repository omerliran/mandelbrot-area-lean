module

public import MandelbrotArea.PeriodicVisits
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
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing all cycles outside one level at a summable total cost
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

open scoped Classical

@[expose] public def omitted (c : ℂ) (q : ℕ) (U : Set ℂ) (n : ℕ) :=
  {z | ¬(q ∣ n ∧ z ∈ tower c q U)}

public theorem omit_le (s : InfiniteReturns c) (v : Level c q U V) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ n, 0 < n →
      localMass c (omitted c q U n) n ≤ n*a n ∧
      ∀ z ∈ fixed c n, z ∈ omitted c q U n → (‖mulAt c z n‖⁻¹)^2 ≤ a n := by
  obtain ⟨W,d⟩ := assign s v
  refine ⟨localMass c (tube c q W)ᶜ,
    mass_outside s.exceptional_mem.1 (repelling s) d.tube_open (d.tube_contains s v),fun n p ↦ ?_⟩
  exact ⟨(mass_le (fun _ h t ↦ d.outside p h t)).trans (visit_bound p _),
    fun _ h t ↦ visit_point p h (d.outside p h t)⟩

public theorem omit_summable (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ localMass c (omitted c q U n) n / n) := by
  obtain ⟨a,t,b⟩ := omit_le s v
  refine Summable.of_norm_bounded_eventually_nat t ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [Real.norm_of_nonneg (div_nonneg (local_nn _ _ _) (by positivity)),
    div_le_iff₀ (by positivity),mul_comm]
  exact (b n p).1

@[expose] public def reduced (c : ℂ) (q : ℕ) (U : Set ℂ) (n : ℕ) :=
  -∑ z ∈ (fixed c n).filter (fun z ↦ q ∣ n ∧ z ∈ tower c q U),
    (mulAt c z n * (mulAt c z n - 1))⁻¹

public lemma point_cost {A : ℝ} (h : 1 < ‖z‖) (p : (‖z‖⁻¹)^2 ≤ A) (d : A < 1/4) :
    ‖(z*(z-1))⁻¹‖ ≤ 2*(‖z‖⁻¹)^2 := by
  have q := zero_lt_one.trans h
  have e : 2 < ‖z‖ := by
    have k := p.trans_lt d
    field_simp at k
    nlinarith
  have y := norm_sub_norm_le z 1
  rw [norm_one] at y
  have o : 0 < ‖z-1‖ := by linarith
  rw [norm_inv,norm_mul]
  field_simp
  linarith

public theorem reduced_summable (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ ‖trace n c - reduced c q U n‖ / n) := by
  obtain ⟨a,t,b⟩ := omit_le s v
  refine Summable.of_norm_bounded_eventually_nat ((omit_summable s v).mul_left 2) ?_
  filter_upwards [eventually_gt_atTop 0,t.tendsto_atTop_zero.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)] with n p e
  rw [Real.norm_of_nonneg (by positivity),← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : trace n c = -∑ z ∈ fixed c n, (mulAt c z n*(mulAt c z n-1))⁻¹ := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact weighted_trace (repelling s) _
  rw [h,reduced,neg_sub_neg,norm_sub_rev]
  rw [← Finset.sum_filter_add_sum_filter_not (fixed c n) (fun z ↦ q ∣ n ∧ z ∈ tower c q U),
    add_sub_cancel_left,localMass,Finset.mul_sum]
  have a' : (fixed c n).filter (· ∈ omitted c q U n) =
      (fixed c n).filter (fun z ↦ ¬(q ∣ n ∧ z ∈ tower c q U)) := by ext; simp [omitted]
  rw [a']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro z m
  obtain ⟨l,x⟩ := Finset.mem_filter.mp m
  exact point_cost (repels (repelling s) p l) ((b n p).2 z l x) e

public theorem off_multiples (s : InfiniteReturns c) (v : Level c q U V) :
    Summable (fun n : ℕ ↦ if q ∣ n then 0 else ‖trace n c‖ / n) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) ?_
    (reduced_summable s v)
  intro n
  split_ifs with p
  · exact div_nonneg (norm_nonneg _) (by positivity)
  simp [reduced,p]

end
end MandelbrotArea.Periods.Susceptibility
