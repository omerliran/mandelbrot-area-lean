module

public import MandelbrotArea.SparseGrowthAlmost
import Mathlib.Tactic.TFAE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Simultaneous control of every return and of the accumulated expansion
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace SparseGrowth
variable {c x y z w : ℂ} {n i j k l m q p : ℕ} {R B A δ ε C L K d s : ℝ}
  {f F : ℂ → ℂ} {V H : ↑components}

open Finset (range)
open Pushforward.Rings Renorm.Recurrence SparsePole Surgery.RootFloor
variable {v : ℕ → ℂ} {a t r u : ℝ} {b : ℕ} {I : Finset ℕ}
variable {h N : ℕ} {D W E : ℝ} {f₀ : ℕ → ℝ}

public lemma Slow.uniform (x : Slow f₀) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, f₀ i ≤ Real.exp (ε*√n) := by
  obtain ⟨N,u⟩ := eventually_atTop.mp (x.bound ε e)
  obtain ⟨k,_,v⟩ := Finset.exists_max_image (range (N+1)) f₀
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  filter_upwards [(slow_const (x.nonneg k)).bound ε e] with n t i g
  rcases lt_or_ge i N with r|r
  · exact (v i (Finset.mem_range.mpr (by omega))).trans t
  exact (u i r).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast g)) e.le))

public lemma Slow.sum (x : Slow f₀) :
    Slow (fun n ↦ ∑ i ∈ range n, f₀ i) := by
  refine ⟨fun _ ↦ Finset.sum_nonneg fun i _ ↦ x.nonneg i,fun ε e ↦ ?_⟩
  filter_upwards [x.uniform (half_pos e),slow_nat.bound _ (half_pos e)] with n a b
  have q := Finset.sum_le_card_nsmul (range n) f₀ (Real.exp (ε/2*√n))
    fun _ w ↦ a _ (Finset.mem_range.mp w).le
  rw [Finset.card_range,nsmul_eq_mul] at q
  refine (q.trans (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

public lemma slow_inverse (s : InfiniteReturns c) :
    Slow (fun n ↦ ‖dyn c n‖⁻¹) :=
  (slow_linear.pow 3).mono (fun _ ↦ by positivity)
    (Eventually.of_forall fun n ↦ (no_short s n).inverse)

public lemma slow_returns (s : InfiniteReturns c) (w : Slow (fun n ↦ ‖dyn c n‖)) :
    Slow (fun n ↦ ‖critical n c‖⁻¹) := by
  have q := slow_linear.add (slow_const zero_le_one)
  refine (((slow_const (by norm_num : (0:ℝ) ≤ 2)).mul w).mul
    (q.pow 3)).mono (fun _ ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
  have y : ‖critical n c‖⁻¹ = 2*‖dyn c n‖*‖dyn c (n+1)‖⁻¹ := by
    have u := norm_ne_zero_iff.mpr (s.nonzero n)
    rw [Rescaling.critical_step]
    field_simp
  rw [y]
  have a := (no_short s (n+1)).inverse
  rw [Nat.cast_add,Nat.cast_one] at a
  exact mul_le_mul_of_nonneg_left a (by positivity)

public lemma slow_expansion (s : InfiniteReturns c) (w : Slow (fun n ↦ ‖dyn c n‖)) :
    Slow (expansion c 0) := by
  have d := (w.mul (slow_returns s w)).sum
  exact d.mono (expansion_nonneg c 0) (Eventually.of_forall fun n ↦
    le_of_eq (by simp only [expansion,Nat.Ico_zero_eq_range,div_eq_mul_inv]))
end SparseGrowth
end
end MandelbrotArea.Periods
