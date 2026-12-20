module

public import MandelbrotArea.SurgeryRootFloorDropDisk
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
# A deep critical return from a decrease in distance to preimages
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

/-- A large distance drop forces a deep return for the actual
critical orbit even when the terminal derivative can grow. -/
public theorem drop_return :
    ∃ A : ℝ, 1 < A ∧ ∀ {c y : ℂ} {n : ℕ} {T E : ℝ}, c ∉ attracting →
      1 ≤ T → 1 ≤ E → ‖dyn c (n+1)‖ ≤ E → y ∈ zeros c n →
      (∀ i < n, ∀ z, (quad c)^[i] z = 0 → A*T^2*E^2*dist y c ≤ dist z c) →
      1 < 64*‖dyn c (n+1)‖ ∧ ‖critical n c‖^2 ≤ ‖dyn c (n+1)‖*dist y c ∧
      Contacts.Deep c n (T*√E) := by
  obtain ⟨K,k,H⟩ := drop_disk
  refine ⟨max K scaleCost,k.trans_le (le_max_left ..),?_⟩
  intro c y n T E s t e u Y G
  have J {B : ℝ} (a : B ≤ max K scaleCost) (i) (j : i < n) (z)
      (Z : (quad c)^[i] z = 0) : B*T^2*E^2*dist y c ≤ dist z c := by
    refine le_trans ?_ (G i j z Z)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a (sq_nonneg _)) (sq_nonneg _)) dist_nonneg
  obtain ⟨b,x,_,M,_,P⟩ := H s t e u Y (J (le_max_left ..))
  have R := P.trans (mul_le_mul_of_nonneg_left M (norm_nonneg _))
  refine ⟨b,R,?_⟩
  intro i l
  obtain ⟨z,⟨a,h,Z⟩,V⟩ := first_root s i
  have W := (J (le_max_right ..) a (h.trans_lt l) z Z).trans V
  have p := one_pos.trans_le scale_one
  have q := one_pos.trans_le e
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ p
  rw [mul_pow,mul_pow,Real.sq_sqrt q.le]
  have S := R.trans (mul_le_mul_of_nonneg_right u dist_nonneg)
  linarith only [W,mul_le_mul_of_nonneg_left S (show 0 ≤ scaleCost*T^2*E by positivity)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
