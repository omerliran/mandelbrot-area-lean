module

public import MandelbrotArea.SurgeryYoungInterpolation
public import MandelbrotArea.RimReturnPlaneSignedResponseSecond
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

/-!
# The forcing primitive as parameter curvature
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

open FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response.Intervals.Allowance.Tangent.Signed

public theorem curvature (s : InfiniteReturns c) (n : ℕ) :
    deriv (deriv (critical n)) c = 2*dyn c n*thirdSum c n := by
  induction n with
  | zero =>
    have h : deriv (critical 0) = fun _ ↦ (1:ℂ) := funext fun a ↦ (hasDerivAt_id' a).deriv
    simp [h,thirdSum]
  | succ n ih =>
    have w := s.nonzero (n+1)
    rw [derivative_step,ih,show thirdSum c (n+1) =
      thirdSum c n+(deriv (critical n) c)^2/dyn c (n+1) from Finset.sum_range_succ _ _,
      mul_add, mul_assoc 2 (dyn c (n+1)) (_ / _),mul_div_cancel₀ _ w,dyn_succ]
    ring

public lemma prefix_bound (s : InfiniteReturns c) (r : 0 < R)
    (h : ∀ i ≤ n, L^2*‖deriv (deriv (critical i)) c‖ ≤ ε*R*‖dyn c i‖)
    (i : ℕ) (v : i ≤ n) : (L^2/R)*‖thirdSum c i‖ ≤ ε/2 := by
  have w := h i v
  rw [curvature s,norm_mul,norm_mul,Complex.norm_two] at w
  rw [div_mul_eq_mul_div,div_le_iff₀ r]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.nonzero i))
  linarith only [w]

public lemma extra_small (s : InfiniteReturns c) (r : 0 < R)
    (h : ∀ i ≤ n, L^2*‖deriv (deriv (critical i)) c‖ ≤ ε*R*‖dyn c i‖) :
    ∀ i j, i ≤ j → j ≤ n → extraCost c R L i j ≤ ε := by
  intro i j e y
  have z := mul_le_mul_of_nonneg_left (norm_sub_le (thirdSum c j) (thirdSum c i))
    (show 0 ≤ L^2/R by positivity)
  unfold extraCost
  linarith only [z,prefix_bound s r h i (e.trans y),prefix_bound s r h j y]
end Young

end
end MandelbrotArea.Periods.Surgery
