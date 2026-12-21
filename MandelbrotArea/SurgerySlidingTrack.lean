module

public import MandelbrotArea.SurgerySlidingConvergence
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
# A direct bound for restarting from the exact orbit derivative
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

@[expose] public def track (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => 2 * critical i c * track c i + 1

/-- A bound for the full mismatch at time i, without any bound on the response. -/
public lemma track_error (s : InfiniteReturns c) (a : ℕ → ℂ) (i : ℕ) :
    ‖track c i - a i‖ * ‖dyn c i‖⁻¹ ≤ defect c a i := by
  induction i with
  | zero => simp [track,dyn,orbit,defect]
  | succ i ih =>
    have w : ‖2*critical i c * (track c i-a i)‖ * ‖dyn c (i+1)‖⁻¹ =
        ‖track c i-a i‖ * ‖dyn c i‖⁻¹ := by
      have u := s.no_center i
      have v := s.nonzero i
      rw [dyn_succ,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_two]
      field_simp
    rw [track,defect,miss,show 2 * critical i c * track c i + 1 - a (i+1) =
      2*critical i c * (track c i-a i) + (2*critical i c*a i+1-a (i+1)) by ring]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
    rw [add_mul,w]
    exact add_le_add ih le_rfl

@[expose] public def splice (c : ℂ) (a : ℕ → ℂ) (k : ℕ) :=
  fun i ↦ if i < k then track c i else a i
end Obstruction.Sliding
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
