module

public import MandelbrotArea.SurgeryRootFloorSecondMass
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
# Mass spacing with either derivative bounded below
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

variable {N : ℕ}

public theorem either_mass (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ {c : ℂ} {k i j : ℕ},
      InfiniteReturns c → Shielded c k B → i < j → j ≤ k →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k j) (Moment.point c k i) ≤ δ →
      (η ≤ ‖dyn c (i+1)‖ ∨ η ≤ ‖dyn c (j+1)‖) →
      weights c k-weights c i ≤ C*(weights c j-weights c i) := by
  obtain ⟨A,a,F⟩ := source b
  have X := one_pos.trans_le a
  have Y := one_pos.trans_le t
  obtain ⟨d,C,p,q,H⟩ := second_mass b t (lt_min g (show 0 < η/(16*T*A) by positivity))
  refine ⟨min d (η/(128*T*A)),C,by positivity,q,?_⟩
  intro c k i j s h l z x y w G
  apply H s h l z x y (w.trans (min_le_left ..))
  rcases G with v|v
  · exact (min_le_right ..).trans (Revisit.subsequent (F s h (norm_nonneg _))
      t l z v x (w.trans (min_le_right ..)))
  exact (min_le_left ..).trans v

/-- A close pair with at least one strong visit cannot lie in an
arbitrarily small initial fraction of the absolute mass. -/
public theorem first_mass (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ {c : ℂ} {k i j : ℕ},
      InfiniteReturns c → Shielded c k B → i < j → j ≤ k →
      ‖Moment.point c k i‖ ≤ T → ‖Moment.point c k j‖ ≤ T →
      dist (Moment.point c k j) (Moment.point c k i) ≤ δ →
      (η ≤ ‖dyn c (i+1)‖ ∨ η ≤ ‖dyn c (j+1)‖) →
      ε*weights c k ≤ weights c j := by
  obtain ⟨d,C,p,q,H⟩ := either_mass b t g
  have v := one_pos.trans_le q
  refine ⟨d,C⁻¹,p,by positivity,?_⟩
  intro c k i j s h l z x y w G
  rw [inv_mul_eq_div,div_le_iff₀ v]
  linarith only [H s h l z x y w G,mul_le_mul_of_nonneg_right q (weights_pos c i).le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
