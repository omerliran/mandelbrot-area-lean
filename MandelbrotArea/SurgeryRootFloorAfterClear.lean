module

public import MandelbrotArea.SurgeryRootFloorDelayMass
public import MandelbrotArea.RimReturnPlaneDuoFloor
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
# Locating a signed peak after an actual return
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

open RigidReturn
open FlightPressure.Chart.Plane (scale_dist)
open Moment (visits)

open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator

/-- The first nearby zero can be replaced by an actual visit.
The endpoint in the conclusion is allowed to equal the cutoff. -/
public theorem after_clear (b : 1 ≤ B) (v : 0 < L) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ {c : ℂ} {k h : ℕ},
      InfiniteReturns c → Shielded c k B → h ≤ k →
      weights c k*proximity c k ≤ L*‖critical k c‖^2 →
      (∀ j < h, A*‖critical k c‖ < ‖critical j c‖) →
      ∃ i : ℕ, h ≤ i ∧ i ≤ k ∧ ε*weights c k < ‖partialSum c (i+1)‖ := by
  obtain ⟨ε,C,p,t,H⟩ := localized b v
  obtain ⟨A,a,G⟩ := delay_mass b (show 1 ≤ max 1 (C*L) from le_max_left ..) (half_pos p)
  refine ⟨ε/2,A,half_pos p,a,?_⟩
  intro c k h s y u w z
  let U := closest c k
  have l : period U-1 ≤ k := Nat.sub_le_iff_le_add.mpr (closest_spec c k).1
  obtain ⟨i,I,S,x,X,R⟩ := H s y l (central_hit U).hit w
  rcases le_or_gt h i with g|g
  · exact ⟨i,g,I.trans l,(mul_lt_mul_of_pos_right (half_lt_self p) (weights_pos c k)).trans S⟩
  change dist x c ≤ C*weights c k*proximity c k at R
  have Z : dist x c ≤ max 1 (C*L)*‖critical k c‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
    linarith only [R,mul_le_mul_of_nonneg_left w (zero_le_one.trans t)]
  have D := (G s y g u z ⟨x,X,Z⟩).trans
    (mul_le_mul_of_nonneg_left (weights_mono c u) (half_pos p).le)
  refine ⟨h,le_rfl,u,?_⟩
  have F := norm_sub_norm_le (partialSum c (i+1)) (partialSum c (h+1))
  rw [norm_sub_rev] at F
  linarith only [D,S,F,segment_mass c g.le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
