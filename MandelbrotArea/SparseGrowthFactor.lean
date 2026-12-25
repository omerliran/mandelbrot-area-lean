module

public import MandelbrotArea.SparseGrowthSum
public import MandelbrotArea.SparseGrowthPolynomial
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
# A single earlier derivative controls the comparison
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

@[expose] public def factor (C : ℝ) (b : ℕ) (c : ℂ) (n : ℕ) :=
  C*(1+(n:ℝ)*(2*((n:ℝ)+1)^3))*toll b n*(‖deriv (critical n) c‖+1)

public lemma slow_factor (p : 0 ≤ C) (b : ℕ)
    (w : Slow (fun n ↦ ‖deriv (critical n) c‖)) : Slow (factor C b c) := by
  have u := slow_const (C:=1) zero_le_one
  have v := slow_const (by norm_num : (0:ℝ) ≤ 2)
  exact (((slow_const p).mul (u.add (slow_nat.mul (v.mul (slow_linear.pow 3))))).mul
    (slow_toll b)).mul (w.add u)

public theorem recurrence (s : InfiniteReturns c) (f : ¬ Ample c) (p : 1 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∃ i, b*i ≤ n ∧
      ‖dyn c n‖ ≤ factor C b c n * ‖dyn c i‖^2 := by
  obtain ⟨C,d,F⟩ := late s f (zero_lt_one.trans p)
  refine ⟨C,d,?_⟩
  filter_upwards [F,eventually_gt_atTop 0] with n g l
  have m := Nat.mul_div_le n b
  have e : n/b+1 ≤ n := by
    have t : 2*(n/b) ≤ n :=
      (Nat.mul_le_mul_right (n/b) (show 2 ≤ b by omega)).trans m
    omega
  have q := g _ (Nat.lt_mul_div_succ n (zero_lt_one.trans p)).le
  obtain ⟨i,h,u⟩ := first_max s (Nat.succ_pos _) e
  refine ⟨i,(Nat.mul_le_mul_left _ (Nat.le_of_lt_succ h)).trans m,q.trans ?_⟩
  have a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (zero_le_one.trans d))
      (toll_nonneg b n)) (show 0 ≤ ‖deriv (critical n) c‖+1 by positivity)
  exact a.trans_eq (by unfold factor;ring)
end SparseGrowth
end
end MandelbrotArea.Periods
