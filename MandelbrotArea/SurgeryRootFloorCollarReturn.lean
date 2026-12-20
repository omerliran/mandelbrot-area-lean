module

public import MandelbrotArea.SurgeryRootFloorCollarWalk
public import MandelbrotArea.SurgeryRootFloorCollarGuard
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
# A return estimate from derivative comparison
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


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

variable {H b α β γ : ℝ}

/-- Derivative distortion on the closed disk through a terminal
root. This does not require the disk to be univalent. -/
public theorem collar_derivative (t : LastDisk.width ≤ T) (p : 0 < η) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x y z : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Collar c n T η r →
      r*‖dyn c n‖ ≤ K → ‖dyn c (n+1)‖ ≤ K →
      (quad c)^[n] x = 0 → dist x c ≤ T*r^2 →
      dist y c ≤ T*r^2 → dist z c ≤ T*r^2 →
      ‖deriv ((quad c)^[n]) y‖ ≤ C*‖deriv ((quad c)^[n]) z‖ := by
  obtain ⟨N,u⟩ := collar_guard t p k
  obtain ⟨C,b,H⟩ := guard_derivative N p T
  refine ⟨C,b,?_⟩
  intro c x y z n r s h D E F X Y Z
  have q := sq_pos_of_pos h.pos
  have a : Punctures.Landing c x n := ⟨F,Punctures.unramified
    (fun _ l ↦ h.strict l (by linarith only [X,mul_pos p q]))⟩
  rw [(state c y n).2.deriv,(state c z n).2.deriv]
  exact H q a X (u s h D E) Y Z

public theorem collar_return (t : LastDisk.width ≤ T) (p : 0 < η) (k : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Collar c n T η r →
      r*‖dyn c n‖ ≤ K → ‖dyn c (n+1)‖ ≤ K →
      (quad c)^[n] x = 0 → dist x c ≤ T*r^2 →
      ‖critical n c‖^2 ≤ C*‖dyn c (n+1)‖*dist x c := by
  obtain ⟨C,b,H⟩ := collar_derivative t p k
  refine ⟨C,b,?_⟩
  intro c x n r s h D E F X
  have Y : c ∈ closedBall c (T*r^2) := mem_closedBall_self (dist_nonneg.trans X)
  have G := (convex_closedBall c (T*r^2)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (state c z n).2.differentiableAt)
    (fun z m ↦ H s h D E F X (mem_closedBall.mp m) (mem_closedBall.mp Y))
    (mem_closedBall.mpr X) Y
  rw [F,sub_zero,← critical_eq,(state c c n).2.deriv,← dist_eq_norm,dist_comm] at G
  change ‖critical n c‖ ≤ C*‖dyn c n‖*dist x c at G
  rw [critical_step]
  linarith only [mul_le_mul_of_nonneg_left G (norm_nonneg (critical n c)),
    sq_nonneg ‖critical n c‖]

end
end MandelbrotArea.Periods.Surgery.RootFloor
