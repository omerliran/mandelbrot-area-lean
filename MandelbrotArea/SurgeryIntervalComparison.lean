module

public import MandelbrotArea.SurgeryIntervalRotation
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
# Comparison with all rotations along a sequence of interval witnesses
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


public theorem witness_comparison (s : InfiniteReturns c) (a : Witness c δ N S) (v : Level c q U V)
    (b : IsPrimitiveRoot t q) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k ∈ Finset.range q,
      ‖response c (t^k)‖^2 * ‖shifted c (S n) 0‖^2 ≤
        2 * ‖sample c (t^k) (S n)‖^2 + 2 * (ε * (Renorm.weights c (N n))^2) := by
  refine (Finset.eventually_all _).mpr ?_
  intro k _
  have h : ‖t^k‖ = 1 := by rw [norm_pow,b.norm'_eq_one v.pos.ne',one_pow]
  have l : (t^k)^q = 1 := by rw [pow_right_comm,b.pow_eq_one,one_pow]
  have G := ((transform_limit s a v h l).norm.pow 2).eventually_lt_const (show ‖(0:ℂ)‖^2 < ε by simpa using e)
  filter_upwards [G] with n a
  have u := weights_pos c (N n)
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg u.le,div_pow,
    div_lt_iff₀ (by positivity)] at a
  rw [← mul_pow,← norm_mul]
  exact (metric_pair (sample c (t^k) (S n)) _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left a.le (by norm_num)))
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
