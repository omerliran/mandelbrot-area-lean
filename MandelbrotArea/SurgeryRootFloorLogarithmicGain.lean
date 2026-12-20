module

public import MandelbrotArea.SurgeryRootFloorDiskSpeed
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
# A logarithmic estimate for the drop in center distance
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


public lemma slope_combine {D₀ D₁ : ℝ} (p : 0 < d) (q : 0 < W) (k : 0 < K)
    (g : 1 ≤ G) (j : d ≤ r^2) (v : D₀-D₁ ≤ K*W/r^2*d)
    (u : r^2/(K*W)/G*D₁ ≤ 1056*d*(Real.log (r^2/d)+12)) :
    D₀*r^2 ≤ 1057*K*W*G*d*(Real.log (r^2/d)+12) := by
  have e := p.trans_le j
  have b := one_pos.trans_le g
  rw [div_mul_eq_mul_div,le_div_iff₀ e] at v
  rw [div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at u
  have B := Real.log_nonneg ((one_le_div p).mpr j)
  linarith only [v,u,mul_le_mul_of_nonneg_right g (show 0 ≤ K*W*d by positivity),
    mul_nonneg B (show 0 ≤ K*W*G*d by positivity),mul_pos (mul_pos (mul_pos k q) b) p]

/-- When the new distance is much smaller than the old one,
the loss in the ratio of the mass to the final sum can be
reduced from quadratic to linear times a logarithm. -/
public theorem logarithmic_gain :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n : ℕ} {r : ℝ}, c ∉ attracting → 0 < n →
      Clear c n r → (quad c)^[n] y = 0 → dist y c ≤ r^2/256 →
      ‖partialSum c (n+1)‖*r^2 ≤ K*weights c n*(1+Contacts.gain c n)*dist y c*
        (Real.log (r^2/dist y c)+12) := by
  obtain ⟨A,t,H⟩ := moving_disk
  refine ⟨1057*A,by linarith only [t],?_⟩
  intro c y n r s j h e d
  have p := one_pos.trans_le t
  have q := sq_pos_of_pos h.pos
  have w := weights_pos c n
  have u : 0 < dist y c := dist_pos.mpr fun z ↦ by
    rw [z,← critical_eq] at e
    exact LocalSize.no_zero s n e
  let R := r^2/(A*weights c n)
  have V : 0 < R := div_pos q (mul_pos p w)
  obtain ⟨C,F,L,J,X,Y⟩ := H s h e d
  obtain ⟨M,N⟩ := disk_inside s j V C
  have G : 1 ≤ 1+Contacts.gain c n := le_add_of_nonneg_right (gain_nonneg s n)
  have P := div_pos V (one_pos.trans_le G)
  have B (a) (Z : a ∈ ball c (R/(1+Contacts.gain c n))) :
      F a ≠ 0 ∧ ‖F a‖ < r^2 := by
    obtain ⟨i,b⟩ := Y a (ball_subset_ball M Z)
    exact ⟨fun z ↦ gap_clear c n a (ball_subset_ball N Z) n (Nat.lt_succ_self n) (b z),
      by linarith only [i,q]⟩
  have D := disk_speed P q (L.mono (ball_subset_ball M)) B
  rw [J,← dist_eq_norm c y,dist_comm c y] at D
  rw [norm_sub_rev] at X
  exact slope_combine u w p G (by linarith only [d,q])
    ((norm_sub_norm_le _ _).trans X) D

end
end MandelbrotArea.Periods.Surgery.RootFloor
