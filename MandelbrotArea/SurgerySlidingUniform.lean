module

public import MandelbrotArea.SurgerySlidingCost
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
# A good response cancels all long windows on every prefix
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

public lemma triangle_sub (c : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    costSum c (a-b) n ≤ costSum c a n + costSum c b n := by
  rw [costSum,costSum,costSum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

public theorem upper (s : InfiniteReturns c) (a : ℕ → ℂ) (n m : ℕ) :
    costSum c (steps c 1 m) n ≤ m * defect c a n + 2*costSum c a n := by
  have z := eq_sub_of_add_eq (shift_id c a m)
  rw [z,← residual_cost,two_mul,← add_assoc]
  exact (triangle_sub c _ _ n).trans (add_le_add ((cost_add c _ a n).trans
    (add_le_add (block_cost s _ n m) le_rfl)) (power_cost s a n m))

public theorem uniform (s : InfiniteReturns c) (h : Coherent c) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n,
      costSum c (steps c 1 m) n ≤ m * (ε * Renorm.weights c n) := by
  obtain ⟨R,_,a,b,g⟩ := h _ (half_pos e)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*R/(ε/2)))] with m k
  intro n
  have p := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos e)).mp k)
    (weights_pos c n).le
  have q := mul_le_mul_of_nonneg_left (g n) (Nat.cast_nonneg m)
  have y := mul_le_mul_of_nonneg_left (bound_mean c b n) (show (0:ℝ) ≤ 2 by norm_num)
  exact (upper s a n m).trans (by linarith only [p,q,y])
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
