module

public import MandelbrotArea.SurgeryRootFloorDropTransfer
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
# Coverage using a logarithmic test on spatial drops
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


/-- A fully dynamical test for coverage. Both the distance drop
and the cancellation ratio may vary along the subsequence. -/
public theorem drop_coverage :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {A : ℝ}, c ∈ exceptional → 0 < A →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ∃ y ∈ zeros c n, ∃ T : ℝ, 1 ≤ T ∧
        (∀ z ∈ zeros c (n-1), T*dist y c < dist z c) ∧
        K*weights c n*(1+Real.log T) < T*‖partialSum c (n+1)‖) → Ample c := by
  obtain ⟨B,u,H⟩ := drop_transfer
  refine ⟨2*B,by linarith only [u],?_⟩
  intro c A s a h
  apply LastDisk.coverage s a one_pos
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨e,y,Y,T,t,V,D⟩,j⟩
  refine ⟨e,?_⟩
  by_contra! g
  have M := Real.log_nonneg t
  have E := mul_pos (one_pos.trans_le u) (weights_pos c n)
  have Z := mul_le_mul_of_nonneg_right (show 1+Contacts.gain c n ≤ 2 by linarith only [g])
    (mul_nonneg E.le (show 0 ≤ 1+Real.log T by positivity))
  linarith only [D,H s.2 j Y t V,Z]

/-- On a sequence of unbounded spatial drops, if the derivative
stays bounded and coverage fails, the cancellation is at least
linear in the drop up to a logarithm. -/
public theorem drop_limit (s : InfiniteReturns c) (f : ¬Ample c) (a : 0 < A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      ∀ y ∈ zeros c n, ∀ T : ℝ, 1 ≤ T →
        (∀ z ∈ zeros c (n-1), T*dist y c < dist z c) →
        T*‖partialSum c (n+1)‖ ≤ K*weights c n*(1+Real.log T) := by
  obtain ⟨K,t,H⟩ := drop_coverage
  refine ⟨K,t,?_⟩
  by_contra X
  apply f
  apply H s.exceptional_mem a
  apply (not_eventually.mp X).mono
  intro n u
  push Not at u
  exact u

end
end MandelbrotArea.Periods.Surgery.RootFloor
