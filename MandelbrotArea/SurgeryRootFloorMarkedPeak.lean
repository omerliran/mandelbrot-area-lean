module

public import MandelbrotArea.SurgeryRootFloorFirstEntry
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
# A signed peak after a separated strong visit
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

/-- After a strong isolated visit on a comparable scale there is
a large complex partial sum. All constants are uniform. -/
public theorem marked_peak (b : 1 ≤ B) (v : 0 < L) :
    ∃ ε A δ η : ℝ, 0 < ε ∧ 1 ≤ A ∧ 0 < δ ∧ 0 < η ∧
    ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      weights c k*proximity c k ≤ L*‖critical k c‖^2 →
      ∃ h ≤ k, ‖critical h c‖ ≤ 2*A*‖critical k c‖ ∧ η ≤ ‖dyn c (h+1)‖ ∧
        (∀ j < h, A*‖critical k c‖ < ‖critical j c‖) ∧
        (∀ j < h, ‖critical h c‖ + δ*‖critical k c‖ ≤ ‖critical j c‖) ∧
        ∃ i : ℕ, h ≤ i ∧ i ≤ k ∧ ε*weights c k < ‖partialSum c (i+1)‖ := by
  obtain ⟨ε,A,p,a,H⟩ := after_clear b v
  obtain ⟨δ,d,G⟩ := first_entry b a
  obtain ⟨η,g,F⟩ := entry_floor b (by linarith only [a] : 1 ≤ 2*A) d
  refine ⟨ε,A,δ,η,p,a,d,g,?_⟩
  intro c k s w Y
  obtain ⟨h,l,X,U,V⟩ := G s w
  exact ⟨h,l,X,F s w l X V,U,V,H s w l Y U⟩

/-- Every strong visit before the first entry has a neighborhood
with bounded count, simultaneously up to the full horizon. -/
public theorem earlier_count (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (v : 0 < L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {T η : ℝ}, 1 ≤ T → 0 < η →
    ∃ R θ : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < θ ∧
    ∀ {k j : ℕ}, Shielded c k B → weights c k*proximity c k ≤ L*‖critical k c‖^2 →
      j ≤ k → (∀ i < j, A*‖critical k c‖ < ‖critical i c‖) →
      η ≤ ‖dyn c (j+1)‖ → ‖Moment.point c k j‖ ≤ T →
      (visits c k k (Moment.point c k j) R).card ≤ N ∧
        ∀ i ∈ visits c k k (Moment.point c k j) R, θ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨ε,A,p,a,H⟩ := after_clear b v
  refine ⟨A,a,?_⟩
  intro T η t g
  obtain ⟨R,θ,N,u,o,G⟩ := peak_window s f b t g p
  refine ⟨R,θ,N,u,o,?_⟩
  intro k j w Y l Z X U
  obtain ⟨i,m,n,W⟩ := H s w l Y Z
  exact G w l X U ⟨i,m,n,W.le⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
