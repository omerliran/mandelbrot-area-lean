module

public import MandelbrotArea.SparseGrowthSegment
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
# All critical values and all precritical points through a given horizon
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

public theorem avoids (s : InfiniteReturns c) (w : Slow (fun n ↦ ‖dyn c n‖))
    (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ z, (quad c)^[i] z = 0 →
      Real.exp (-(ε*√n)) < dist z c := by
  filter_upwards [((slow_full s w).add (slow_const zero_le_one)).bound ε e]
    with n h i l z g
  by_contra! a
  have t := prefix_charge s.exceptional_mem.2 g (Nat.lt_succ_of_le l) a
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),one_mul] at t
  linarith only [t,h]

public theorem critical_away (s : InfiniteReturns c) (w : Slow (fun n ↦ ‖dyn c n‖))
    (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ i ≤ n,
      Real.exp (-(ε*√n)) < ‖critical i c‖ := by
  filter_upwards [((slow_returns s w).add (slow_const zero_le_one)).uniform e]
    with n h i l
  rw [Real.exp_neg,← inv_lt_inv₀ (norm_pos_iff.mpr (s.no_center i))
      (inv_pos.mpr (Real.exp_pos _)),inv_inv]
  linarith only [h i l]

public theorem joint :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∀ i ≤ n, Real.exp (-(ε*√n)) < ‖critical i c‖) ∧
      (∀ i ≤ n, ∀ z, (quad c)^[i] z = 0 → Real.exp (-(ε*√n)) < dist z c) ∧
      ∀ i m : ℕ, i+m ≤ n →
        Real.exp (-(ε*√n)) ≤ ‖deriv ((quad c)^[m]) (critical i c)‖ ∧
        ‖deriv ((quad c)^[m]) (critical i c)‖ ≤ Real.exp (ε*√n) := by
  filter_upwards [dynamical_ae] with c w s ε e
  exact (critical_away s (w s) e).and ((avoids s (w s) e).and (segments s (w s) e))
end SparseGrowth
end
end MandelbrotArea.Periods
