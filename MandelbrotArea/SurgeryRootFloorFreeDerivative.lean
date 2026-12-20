module

public import MandelbrotArea.SurgeryRootFloorFreeSpeed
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
# A derivative bound using the value at the base point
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

variable {l q p : ℕ}

/-- Absolute derivative bound in terms of the value at the base.
Only the derivative of the single terminal iterate is assumed bounded. -/
public theorem free_derivative (t : 1 ≤ T) (p : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {m : ℕ} {d : ℝ},
      c ∉ attracting → ‖dyn c (m+1)‖ ≤ 1 → 0 < d →
      (∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → (T+η)*d ≤ dist x c) →
      ∀ z ∈ ball c (T*d), deriv ((quad c)^[m]) z ≠ 0 ∧
        ‖deriv ((quad c)^[m]) z‖ < C*‖critical m c‖/d := by
  obtain ⟨C,b,H⟩ := free_speed t p
  have a := one_pos.trans_le b
  have u := one_pos.trans_le t
  have q : 0 < C*Real.exp (C*T) := by positivity
  refine ⟨C*Real.exp (C*T)+1,by linarith only [q],?_⟩
  intro c m d s E o G
  have P (i) (l : i ≤ m) (x) (X : x ∈ ball c (T*d)) : (quad c)^[i] x ≠ 0 := by
    intro w
    linarith only [G i l x w,mem_ball.mp X,mul_pos p o]
  obtain ⟨g,U₀,_,F⟩ := ((iterate_entire c m).mono (subset_univ _)).exists_log (P m le_rfl)
  have J (x) (X : x ∈ ball c (T*d)) : ‖deriv g x‖ ≤ C/d := by
    rw [Rescaling.log_derivative isOpen_ball U₀ F X,le_div_iff₀ o,mul_comm]
    exact H s E o G (mem_ball.mp X).le
  intro z Z
  have y : c ∈ ball c (T*d) := mem_ball_self (by positivity)
  have L₀ := (convex_ball c (T*d)).norm_image_sub_le_of_norm_deriv_le
    (fun x X ↦ (U₀ x X).differentiableAt) J y Z
  rw [← dist_eq_norm z c] at L₀
  have W : (g z).re ≤ C*T + (g c).re := by
    have B₀ := (Complex.re_le_norm (g z-g c)).trans L₀
    rw [Complex.sub_re] at B₀
    have J₀ := mul_le_mul_of_nonneg_left (mem_ball.mp Z).le (show 0 ≤ C/d by positivity)
    rw [show C/d*(T*d) = C*T by field_simp] at J₀
    linarith only [B₀,J₀]
  have Y : ‖(quad c)^[m] z‖ ≤ Real.exp (C*T)*‖critical m c‖ := by
    rw [critical_eq,F _ y,F _ Z,Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
    exact Real.exp_le_exp.mpr W
  refine ⟨?_,?_⟩
  · rw [(state c z m).2.deriv]
    exact Punctures.unramified fun _ j ↦ P _ j.le z Z
  have N := H s E o G (mem_ball.mp Z).le
  rw [Rescaling.speed,norm_div,← mul_div_assoc,
    div_le_iff₀ (norm_pos_iff.mpr (P _ le_rfl z Z))] at N
  rw [lt_div_iff₀ o]
  linarith only [N,mul_le_mul_of_nonneg_left Y a.le,norm_pos_iff.mpr (LocalSize.no_zero s m)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
