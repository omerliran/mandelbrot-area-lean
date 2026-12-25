module

public import MandelbrotArea.SparseGrowthFactor
public import MandelbrotArea.SparseGrowthEnvelope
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
# Equivalence of slow growth in the dynamical and parameter variables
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

public theorem transfer (s : InfiniteReturns c) (f : ¬ Ample c)
    (w : Slow (fun n ↦ ‖deriv (critical n) c‖)) : Slow (fun n ↦ ‖dyn c n‖) := by
  obtain ⟨C,a,F⟩ := recurrence s f (by norm_num : 1 < 16)
  exact inherit_rate (slow_factor (zero_le_one.trans a) 16 w)
    (by simp [dyn,orbit]) (fun _ ↦ norm_nonneg _) F

public theorem equivalence (s : InfiniteReturns c) (f : ¬ Ample c) :
    Slow (fun n ↦ ‖deriv (critical n) c‖) ↔ Slow (fun n ↦ ‖dyn c n‖) := by
  refine ⟨transfer s f,fun w ↦ (w.mul (slow_linear.pow 4)).mono (fun _ ↦ norm_nonneg _) ?_⟩
  exact Eventually.of_forall fun n ↦ (no_short s n).parameter

public theorem coverage (s : InfiniteReturns c)
    (w : Slow (fun n ↦ ‖deriv (critical n) c‖)) (e : 0 < ε)
    (h : ∃ᶠ n : ℕ in atTop, Real.exp (ε*√n) < ‖dyn c n‖) : Ample c := by
  by_contra f
  obtain ⟨_,p,q⟩ := (h.and_eventually ((transfer s f w).bound ε e)).exists
  exact p.not_ge q
end SparseGrowth
end
end MandelbrotArea.Periods
