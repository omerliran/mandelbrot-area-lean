module

public import MandelbrotArea.SurgeryRootFloorSmall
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
# A lower bound on the distance to centers from the largest derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
open Renorm.Envelope.DiameterGrowth

/-- This bound has no renormalization or coverage assumption. -/
public theorem peak :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {B : ℝ},
      c ∉ attracting → (∀ i ≤ n, ‖dyn c i‖ ≤ B) →
      1 ≤ K*((n:ℝ)+2)^8 * B^2 * proximity c n := by
  obtain ⟨K,t,J⟩ := polynomial_compare
  refine ⟨4*K,by linarith only [t],?_⟩
  intro c n B s h
  obtain ⟨z,e,a⟩ := J s n
  have u : 0 ≤ K := zero_le_one.trans t
  have p := (proximity_pos s n).le
  have b : 0 ≤ B := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  have m : mass c (n+1) ≤ ((n:ℝ)+1)*B := by
    simpa [FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.mass] using Finset.sum_le_sum (s:=Finset.range (n+1))
      (f:=fun i ↦ ‖dyn c i‖) (g:=fun _ ↦ B)
      (fun i I ↦ h _ (Nat.le_of_lt_succ (Finset.mem_range.mp I)))
  refine (precritical_floor s e h).trans ?_
  calc
    _ ≤ 4*((n:ℝ)+2)^3 * (((n:ℝ)+1)*B) * B *
        (K*((n:ℝ)+1)^4*proximity c n) := by gcongr
    _ ≤ 4*((n:ℝ)+2)^3 * (((n:ℝ)+2)*B) * B *
        (K*((n:ℝ)+2)^4*proximity c n) := by gcongr <;> norm_num
    _ = _ := by ring

end
end MandelbrotArea.Periods.Surgery.RootFloor
