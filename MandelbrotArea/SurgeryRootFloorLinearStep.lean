module

public import MandelbrotArea.SurgeryRootFloorTwoBounds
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
# Retaining the complex direction of each inverse displacement
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {S T : ℝ} {b : ℕ → ℝ}

/-- For a small change of parameter the desired inverse step differs
from its linear term by a multiple of the *current* displacement scale. -/
public theorem linear_step (p : 0 < R) (t : 0 < T) (u : T ≤ R/4)
    (h : 0 < B) (v : 0 < L)
    (e : ∀ z ∈ ball c (R/2), deriv ((quad c)^[i+1]) z ≠ 0 ∧
      ‖(deriv ((quad c)^[i+1]) z)⁻¹‖ < B ∧ ‖(deriv ((quad c)^[i+1]) z)⁻¹‖ < L)
    (X : (quad c)^[i] x = critical i a) (D : dist x c + 2*B*dist c a < T) :
    ∃ w, (quad c)^[i+1] w = critical (i+1) a ∧
      ‖w-x-(dyn c (i+1))⁻¹*(a-c)‖ ≤ (16*dist c a/R*L)*T := by
  let F := (quad c)^[i+1]
  have V : AnalyticOnNhd ℂ (deriv F)⁻¹ (ball c (R/2)) :=
    ((iterate_entire c (i+1)).deriv.mono (subset_univ _)).inv (fun z Z ↦ (e z Z).1)
  have J : ∀ z ∈ ball c T, deriv F z ≠ 0 ∧ ‖(deriv F z)⁻¹‖ < B ∧
      ‖(deriv F z)⁻¹-(dyn c (i+1))⁻¹‖ < 8*L/R*T := by
    intro z Z
    have U := e z (ball_subset_ball (by linarith only [p,u]) Z)
    refine ⟨U.1,U.2.1,?_⟩
    have A := local_variation p V (fun z Z ↦ (e z Z).2.2) u Z
    simp only [Pi.inv_apply,F,(state c c (i+1)).2.deriv] at A
    exact A
  have M : critical (i+1) a-F x = a-c := by
    unfold F
    rw [iterate_succ_apply',X]
    change (critical i a)^2 + a - ((critical i a)^2 + c) = a-c
    ring
  have Y : dist (F x) (critical (i+1) a) = dist c a := by
    rw [dist_comm,dist_eq_norm,M,← dist_eq_norm,dist_comm]
  have A : AnalyticOnNhd ℂ F (closedBall c T) :=
    (iterate_entire c _).mono (subset_univ _)
  obtain ⟨w,W,_,E⟩ := retain A (by positivity : 0 < 8*L/R*T) h J
    (show dist x c + 2*B*dist (F x) (critical (i+1) a) < T by rwa [Y])
  rw [M,Y] at E
  exact ⟨w,W,E.trans_eq (by ring)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
