module

public import MandelbrotArea.SurgerySlidingSplice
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Every length detects the optimal cost arbitrarily late
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
namespace Obstruction.Sliding
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public theorem eventual_cost (s : InfiniteReturns c) (e : 0 ≤ R) (h : Limited a)
    (v : ∀ᶠ n in atTop, defect c a n ≤ R * Renorm.weights c n) : R ∈ feasible c := by
  obtain ⟨k,u⟩ := eventually_atTop.1 v
  refine ⟨splice c a k,limited_splice c h k,fun n ↦ ?_⟩
  rcases lt_or_ge n k with b|b
  · rw [before c a b]
    exact mul_nonneg e (weights_pos _ _).le
  exact (later s _ b).trans (u n b)

public theorem recurrent (s : InfiniteReturns c) (b : R < optimalCost c) (g : 0 < m) :
    ∃ᶠ n in atTop, m * (R * Renorm.weights c n) < windows c m n := by
  by_cases v : 0 ≤ R
  · by_contra! w
    refine b.not_ge (optimal_le (eventual_cost s v (limited_trial s m) ?_))
    filter_upwards [w] with n y
    rwa [trial_cost s g,div_le_iff₀ (by exact_mod_cast g : (0:ℝ)<m),mul_comm (R*_)]
  refine Frequently.of_forall fun n ↦ ?_
  rw [← formula s]
  exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by exact_mod_cast g : (0:ℝ)<m)
    (mul_neg_of_neg_of_pos (lt_of_not_ge v) (weights_pos _ _))) (nonnegative ..)
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
