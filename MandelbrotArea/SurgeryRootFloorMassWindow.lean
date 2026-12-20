module

public import MandelbrotArea.SurgeryRootFloorLocalWindow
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
# Visit counts by absolute mass and by signed partial sums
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

public theorem mass_window (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) :
    ∃ R θ : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < θ ∧
    ∀ {c : ℂ} {k j : ℕ}, InfiniteReturns c → Shielded c k B → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖Moment.point c k j‖ ≤ T →
      α*weights c k ≤ weights c k-weights c j →
      (visits c k k (Moment.point c k j) R).card ≤ N ∧
        ∀ i ∈ visits c k k (Moment.point c k j) R, θ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨d,r,H⟩ := before_mass b t g p
  obtain ⟨R,θ,N,u,v,G⟩ := local_window b t g (show 0 < η*α/2 by positivity) r
  refine ⟨R,θ,N,u,v,?_⟩
  intro c k j s f l z P A
  apply G s f l z P
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at P
  exact fun i a _ y ↦ H s f a l z P y A

public theorem peak_window (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) :
    ∃ R θ : ℝ, ∃ N : ℕ, 0 < R ∧ 0 < θ ∧
    ∀ {k j : ℕ}, Shielded c k B → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖Moment.point c k j‖ ≤ T →
      (∃ l : ℕ, j ≤ l ∧ l ≤ k ∧ α*weights c k ≤ ‖partialSum c (l+1)‖) →
      (visits c k k (Moment.point c k j) R).card ≤ N ∧
        ∀ i ∈ visits c k k (Moment.point c k j) R, θ ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨d,r,H⟩ := before_peak s f b (show 1 ≤ T+1 by linarith only [t]) g p
  obtain ⟨R,θ,N,u,v,G⟩ := local_window b t g (show 0 < η*α/2 by positivity) r
  refine ⟨R,θ,N,u,v,?_⟩
  intro k j w l z P A
  apply G s w l z P
  have J := P.trans (show T ≤ T+1 by linarith)
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at J
  exact fun i a x y ↦ H w a l z x J y A

end
end MandelbrotArea.Periods.Surgery.RootFloor
