module

public import MandelbrotArea.SparseGrowthUniform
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
# Two-sided dynamical bounds on all segments through a given horizon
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

public lemma quotient (s : InfiniteReturns c) (i m : ℕ) :
    ‖deriv ((quad c)^[m]) (critical i c)‖ = ‖dyn c (m+i)‖ * ‖dyn c i‖⁻¹ := by
  rw [dyn_add,norm_mul,mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr (s.nonzero i))]

public lemma split_exp (ε : ℝ) (n : ℕ) :
    Real.exp (ε/2*√n) * Real.exp (ε/2*√n) = Real.exp (ε*√n) := by
  rw [← Real.exp_add]
  congr 1
  ring

public theorem segments (s : InfiniteReturns c) (w : Slow (fun n ↦ ‖dyn c n‖))
    (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ i m : ℕ, i+m ≤ n →
      Real.exp (-(ε*√n)) ≤ ‖deriv ((quad c)^[m]) (critical i c)‖ ∧
      ‖deriv ((quad c)^[m]) (critical i c)‖ ≤ Real.exp (ε*√n) := by
  filter_upwards [w.uniform (half_pos e),(slow_inverse s).uniform (half_pos e)]
    with n d a i m l
  have p := norm_pos_iff.mpr (s.nonzero i)
  have q := norm_pos_iff.mpr (s.nonzero (m+i))
  rw [quotient s,Real.exp_neg]
  constructor
  · rw [← inv_le_inv₀ (by positivity) (by positivity),inv_inv,mul_inv,inv_inv]
    exact (mul_le_mul (a (m+i) (by omega)) (d i (by omega)) p.le (Real.exp_pos _).le).trans_eq
      (split_exp ε n)
  exact (mul_le_mul (d (m+i) (by omega)) (a i (by omega)) (inv_nonneg.mpr p.le)
    (Real.exp_pos _).le).trans_eq (split_exp ε n)

public lemma slow_full (s : InfiniteReturns c) (w : Slow (fun n ↦ ‖dyn c n‖)) :
    Slow (fun n ↦ expansion c 0 (n+1)) := by
  have v := (slow_expansion s w).add (w.mul (slow_returns s w))
  apply v.mono (fun n ↦ expansion_nonneg _ _ _) (Eventually.of_forall _)
  intro n
  simp only [expansion,Nat.Ico_zero_eq_range,Finset.sum_range_succ,div_eq_mul_inv,le_refl]
end SparseGrowth
end
end MandelbrotArea.Periods
