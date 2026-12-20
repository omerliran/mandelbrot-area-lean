module

public import MandelbrotArea.SurgeryRootFloorTailError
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
# Mass comparison over whole matched segments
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

/-- The same relative error controls the absolute and complex sums.
Only one of the two end times has to be at or below k. -/
public theorem matched_mass (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B → j ≤ k →
      η ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      ∀ h : ℕ, h+j ≤ k →
        ‖dyn c (i+1)*(partialSum c (h+i+1)-partialSum c (i+1)) -
          dyn c (j+1)*(partialSum c (h+j+1)-partialSum c (j+1))‖ ≤
            ε*(‖dyn c (j+1)‖*(weights c (h+j)-weights c j)) ∧
        |‖dyn c (i+1)‖*(weights c (h+i)-weights c i) -
          ‖dyn c (j+1)‖*(weights c (h+j)-weights c j)| ≤
            ε*(‖dyn c (j+1)‖*(weights c (h+j)-weights c j)) := by
  obtain ⟨d,p,H⟩ := matched_ratios b t g e
  refine ⟨d,p,?_⟩
  intro c k i j s v u f x y h l
  have G := tail_error (h:=h) (f:=fun a ↦ dyn c (i+1) / dyn c (a+(i+1)))
    (g:=fun a ↦ dyn c (j+1) / dyn c (a+(j+1))) (ε:=ε)
    (fun a m ↦ H s v u f x y a (by omega))
  simpa only [tail_sum,tail_norm] using G

end
end MandelbrotArea.Periods.Surgery.RootFloor
