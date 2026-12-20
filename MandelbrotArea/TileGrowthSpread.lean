module

public import MandelbrotArea.TileGrowthNeighbors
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

/-!
# Propagation to every index in a fixed time interval
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- A large tile places a uniform lower bound on every tile at a
fixed bounded time difference. The threshold does not use the level. -/
public lemma spread (p : 0 < t) (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c : ℂ} {q i j : ℕ} {U V : Set ℂ}, Level c q U V →
      i ≤ j+m → j ≤ i+m → t < width c q U i → r < width c q U j := by
  induction m with
  | zero =>
    refine ⟨t,p,?_⟩
    intro c q i j U V h I J W
    rwa [show j=i by omega]
  | succ m ih =>
    obtain ⟨r,a,G⟩ := ih
    refine ⟨min (r/4) (r^2/4),by positivity,?_⟩
    intro c q i j U V h I J W
    by_cases same : j = i
    · subst j
      have Y := G h (Nat.le_add_right i m) (Nat.le_add_right i m) W
      exact lt_of_le_of_lt (min_le_left ..) (by linarith only [a,Y])
    by_cases u : j ≤ i
    · have Y := G h (by omega : i ≤ j+1+m) (by omega) W
      have Z := (successive h j).2
      exact lt_of_le_of_lt (min_le_left ..) (by linarith only [Y,Z])
    have Y := G h (by omega : i ≤ j-1+m) (by omega) W
    have Z := (successive h (j-1)).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at Z
    have D := mul_self_lt_mul_self a.le Y
    exact lt_of_le_of_lt (min_le_right ..) (by linarith only [Z,D])

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
