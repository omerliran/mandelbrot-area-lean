module

public import MandelbrotArea.SurgeryRootFloorCollarScale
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
# A return and a derivative floor at every fixed drop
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

/-- At any fixed drop, a bound on just the terminal derivative
forces both a small return and a positive derivative floor. -/
public theorem fixed_drop (k : 1 ≤ K) (p : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ K → y ∈ zeros c n →
      (∀ i < n, ∀ z, (quad c)^[i] z = 0 → (1+η)*dist y c ≤ dist z c) →
      ‖critical n c‖^2 ≤ B*‖dyn c (n+1)‖*dist y c ∧
      1 ≤ B*scaleCost*‖dyn c (n+1)‖ := by
  let δ := min η 1
  have u : 0 < δ := lt_min p one_pos
  have v : 1 ≤ √scaleCost := Real.one_le_sqrt.mpr scale_one
  have a : K ≤ √scaleCost*K := le_mul_of_one_le_left (zero_le_one.trans k) v
  obtain ⟨B,b,H⟩ := collar_return (le_refl LastDisk.width)
    (show 0 < δ/8 by positivity) (k.trans a)
  refine ⟨B,b,?_⟩
  intro c y n s E Y G
  obtain ⟨x,r,X,L₀,D,h,F,U₀⟩ := collar_scale u (min_le_right _ _) s E Y
    (fun i l z Z ↦ (mul_le_mul_of_nonneg_right
      (add_le_add_right (min_le_left _ _) 1) dist_nonneg).trans (G i l z Z))
  have J := H s h U₀ (E.trans a) X F.le
  have q := one_pos.trans_le b
  have T := norm_pos_iff.mpr (LocalSize.no_zero s n)
  refine ⟨J.trans (mul_le_mul_of_nonneg_left L₀ (by positivity)),?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos T)
  exact (one_mul _).le.trans (J.trans ((mul_le_mul_of_nonneg_left D
    (by positivity)).trans_eq (by ring)))

/-- No upper bound on the terminal derivative is needed for
the positive lower bound. -/
public theorem fixed_floor (p : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting →
      y ∈ zeros c n →
      (∀ i < n, ∀ z, (quad c)^[i] z = 0 → (1+η)*dist y c ≤ dist z c) →
      1 ≤ A*‖dyn c (n+1)‖ := by
  obtain ⟨B,b,H⟩ := fixed_drop le_rfl p
  have a := one_le_mul_of_one_le_of_one_le b scale_one
  refine ⟨B*scaleCost,a,?_⟩
  intro c y n s Y G
  rcases le_total ‖dyn c (n+1)‖ 1 with e|e
  · exact (H s e Y G).2
  exact one_le_mul_of_one_le_of_one_le a e

end
end MandelbrotArea.Periods.Surgery.RootFloor
