module

public import MandelbrotArea.SurgeryRootFloorForwardWindow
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
# A cumulative derivative estimate independent of the interval length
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

/-- A drop across a time interval has a derivative cost depending
only on the radii and the starting time. The interval length can
be arbitrary. -/
public theorem time_window :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ {c y : ℂ} {m n : ℕ} {d T : ℝ},
      c ∈ exceptional → 0 < d → 1 < T → 0 < m → y ∈ zeros c n → dist y c ≤ d →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → 4*T*d ≤ dist x c) →
      (T+1)*(-Real.log (B*forward c m n)) ≤
        2*Real.log (C*((m:ℝ)+1)^3/(T*d)) := by
  obtain ⟨B,C,b,a,H⟩ := forward_window
  refine ⟨B,2*C,b,by linarith only [a],?_⟩
  intro c y m n d T s o t l Y W G
  have a₀ := one_pos.trans_le a
  have q := one_pos.trans t
  have P : T*d ≤ 1 := by
    have J := G 0 l 0 (by simp)
    have X : ‖c‖ ≤ 2 := critical_bound s.1 0
    rw [dist_zero_left] at J
    linarith only [J,X]
  have V : 1 ≤ ((m:ℝ)+1)^3 := one_le_pow₀ (by simp)
  have D := norm_pos_iff.mpr (no_short_of_out s.2 m).nonzero
  have K := norm_pos_iff.mpr (LocalSize.no_zero s.2 m)
  rcases lt_or_ge (B*forward c m n) 1 with h|h
  · apply (H s.2 o t Y W G h).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have F := cubic (no_short_of_out s.2 m)
    have J : ‖critical m c‖ ≤ 2*((m:ℝ)+1)^3*‖dyn c m‖ := by
      linarith only [critical_bound s.1 m,F]
    linarith only [mul_le_mul_of_nonneg_right J (show 0 ≤ C*T*d by positivity)]
  apply le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (neg_nonpos.mpr (Real.log_nonneg h)))
  apply mul_nonneg (by norm_num)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity),one_mul]
  exact P.trans (one_le_mul_of_one_le_of_one_le (by linarith only [a]) V)

end
end MandelbrotArea.Periods.Surgery.RootFloor
