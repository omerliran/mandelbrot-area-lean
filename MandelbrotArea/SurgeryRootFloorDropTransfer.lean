module

public import MandelbrotArea.SurgeryRootFloorLogarithmicGain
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
# Comparison for every factor of decrease in distance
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


/-- No clearance radius appears in this comparison. The same
constant works for all ratios T, allowing the ratio to vary with
the parameter and depth. -/
public theorem drop_transfer :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n : ℕ} {T : ℝ}, c ∉ attracting → 0 < n →
      y ∈ zeros c n → 1 ≤ T → (∀ z ∈ zeros c (n-1), T*dist y c < dist z c) →
      T*‖partialSum c (n+1)‖ ≤ K*weights c n*(1+Contacts.gain c n)*(1+Real.log T) := by
  obtain ⟨A,u,H⟩ := logarithmic_gain
  have b := width_one
  have p := one_pos.trans_le b
  have v := one_pos.trans_le u
  have Q : 1 ≤ 256*LastDisk.width*A := one_le_mul_of_one_le_of_one_le
    (by linarith only [b]) u
  refine ⟨256*LastDisk.width*A,Q,?_⟩
  intro c y n T s j Y t V
  have W := weights_pos c n
  have l := Real.log_nonneg t
  have g : 1 ≤ 1+Contacts.gain c n := le_add_of_nonneg_right (gain_nonneg s n)
  have q := one_pos.trans_le t
  rcases le_or_gt T (256*LastDisk.width) with h|h
  · refine (mul_le_mul (h.trans (le_mul_of_one_le_right (by positivity) u))
      (show ‖partialSum c (n+1)‖ ≤ weights c n from partialSum_le le_rfl)
      (norm_nonneg _) (zero_le_one.trans Q)).trans ?_
    exact (le_mul_of_one_le_right (by positivity) g).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans g))
        (le_add_of_nonneg_right l))
  have e : (quad c)^[n] y = 0 := by
    obtain ⟨i,m,z⟩ := Y
    rcases m.eq_or_lt with a|a
    · rwa [← a]
    exact ((V y ⟨i,by omega,z⟩).not_ge (le_mul_of_one_le_left dist_nonneg t)).elim
  have d : 0 < dist y c := dist_pos.mpr fun a ↦ by
    rw [a,← critical_eq] at e
    exact LocalSize.no_zero s n e
  let r := √(T*dist y c/LastDisk.width)
  have r₀ : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have r₁ : r^2 = T*dist y c/LastDisk.width := Real.sq_sqrt (by positivity)
  have r₂ : LastDisk.width*r^2 = T*dist y c := by rw [r₁,mul_div_cancel₀ _ p.ne']
  have D : Clear c n r := by
    refine ⟨r₀,?_⟩
    intro i m z E
    rw [r₂]
    exact V z ⟨i,by omega,E⟩
  have J : dist y c ≤ r^2/256 := by
    apply (mul_le_mul_iff_right₀ p).mp
    linarith only [mul_lt_mul_of_pos_right h d,r₂]
  have M : Real.log (r^2/dist y c)+12 ≤ 256*(1+Real.log T) := by
    have U : r^2/dist y c ≤ T := (div_le_iff₀ d).mpr
      ((le_mul_of_one_le_left (sq_nonneg r) b).trans_eq r₂)
    linarith only [l,Real.log_le_log (by positivity) U]
  have L := H s j D e J
  have B := (L.trans (mul_le_mul_of_nonneg_left M
    (mul_nonneg (mul_nonneg (mul_pos v W).le (zero_le_one.trans g)) d.le)))
  apply (mul_le_mul_iff_left₀ d).mp
  linarith only [mul_le_mul_of_nonneg_left B p.le,congrArg (‖partialSum c (n+1)‖ * ·) r₂]

end
end MandelbrotArea.Periods.Surgery.RootFloor
