module

public import MandelbrotArea.SurgeryRootFloorClearGain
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
# A converse estimate for gains at every depth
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


/-- Uniformly in the parameter, depth, and choice of precritical
point. Taking the nearest point gives the distance comparison. -/
public theorem earlier_root :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting → 0 < n → y ∈ zeros c n →
      ∃ z ∈ zeros c (n-1), (‖partialSum c (n+1)‖/weights c n)^2*dist z c ≤
        K*(1+Contacts.gain c n)*dist y c := by
  obtain ⟨A,t,H⟩ := clear_gain
  have L := one_le_mul_of_one_le_of_one_le width_one t
  refine ⟨2*(LastDisk.width*A),by linarith only [L],?_⟩
  rintro c y n s j ⟨i,l,Y⟩
  have w := weights_pos c n
  let δ := ‖partialSum c (n+1)‖/weights c n
  have b : δ ≤ 1 := (div_le_one w).mpr (partialSum_le (le_refl _))
  have p : 0 ≤ δ := div_nonneg (norm_nonneg _) w.le
  have u : 1 ≤ 1+Contacts.gain c n := le_add_of_nonneg_right (gain_nonneg s n)
  rcases l.eq_or_lt with h|q
  case inr =>
    exact ⟨y,⟨i,by omega,Y⟩,mul_le_mul_of_nonneg_right
      ((pow_le_one₀ p b (n:=2)).trans
        (one_le_mul_of_one_le_of_one_le (by linarith only [L] : 1 ≤ 2*(LastDisk.width*A)) u)) dist_nonneg⟩
  subst i
  have D : 0 < dist y c := dist_pos.mpr fun z ↦ by
    rw [z,← critical_eq] at Y
    exact LocalSize.no_zero s n Y
  have P := one_pos.trans_le u
  have Q := one_pos.trans_le t
  by_contra! e
  have k : 0 < δ := p.lt_of_ne fun a ↦ by
    have B := e 0 ⟨0,Nat.zero_le _,rfl⟩
    change _ < δ^2*dist 0 c at B
    rw [← a,zero_pow (by decide : 2 ≠ 0),zero_mul] at B
    exact B.not_ge (mul_nonneg (mul_nonneg (by linarith only [L]) P.le) D.le)
  let r := √(2*A*(1+Contacts.gain c n)*dist y c/δ^2)
  have R : 0 < r := Real.sqrt_pos_of_pos (by positivity)
  have Z : δ^2*r^2 = 2*A*(1+Contacts.gain c n)*dist y c := by
    unfold r
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have F : Clear c n r := by
    refine ⟨R,?_⟩
    intro i l z V
    have G := e z ⟨i,by omega,V⟩
    change _ < δ^2*dist z c at G
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos k)).mp
    linarith only [G,congrArg (LastDisk.width * ·) Z]
  have J := H s j F Y
  change δ^2*r^2 ≤ _ at J
  linarith only [J,Z,mul_pos (mul_pos Q P) D]

end
end MandelbrotArea.Periods.Surgery.RootFloor
