module

public import MandelbrotArea.SurgeryRootFloorFindCenter
public import MandelbrotArea.SurgeryLastDiskCoverage
public import MandelbrotArea.RimReturnPlaneMotionWindow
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
# Transferring a dynamical distance drop to the parameter plane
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


public lemma center_gain (s : c ∉ attracting) (j : 0 < n) (g : 1 ≤ G)
    (e : critical n a = 0) (v : Schottky.clear c (G*dist a c) n) :
    G ≤ 1+Contacts.gain c n := by
  have L : proximity c n ≤ dist a c := le_of_not_gt fun d ↦
    gap_clear c n a (mem_ball.mpr d) n (Nat.lt_succ_self n) e
  have Q : G*dist a c ≤ proximity c (n-1) := distance_lower (by
    rwa [Nat.sub_add_cancel j])
  rw [Contacts.gain,add_sub_cancel,le_div_iff₀ (proximity_pos s n)]
  exact (mul_le_mul_of_nonneg_left L (zero_le_one.trans g)).trans Q

/-- The gain in parameter space controls the gain in dynamical
space, with a quadratic loss in the complex cancellation ratio. -/
public theorem clear_gain :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting → 0 < n →
      Clear c n r → (quad c)^[n] y = 0 →
      (‖partialSum c (n+1)‖/weights c n)^2*r^2 ≤
        K*(1+Contacts.gain c n)*dist y c := by
  obtain ⟨A,t,H⟩ := find_center
  refine ⟨2*A,by linarith only [t],?_⟩
  intro c y n r s j h Y
  let δ := ‖partialSum c (n+1)‖/weights c n
  have w := weights_pos c n
  have u := gain_nonneg s n
  have Q := one_pos.trans_le t
  by_contra! e
  have p : 0 < δ := lt_of_le_of_ne (div_nonneg (norm_nonneg _) w.le) (by
    intro z
    change _ < δ^2*r^2 at e
    rw [← z,zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    exact e.not_ge (mul_nonneg (by positivity) dist_nonneg))
  have g : 1 ≤ 2*(1+Contacts.gain c n) := by linarith only [u]
  obtain ⟨a,f,_,V⟩ := H s h Y p (div_mul_cancel₀ _ w.ne').le g
    (by unfold δ; linarith only [e])
  linarith only [center_gain s j g f V,u]

end
end MandelbrotArea.Periods.Surgery.RootFloor
