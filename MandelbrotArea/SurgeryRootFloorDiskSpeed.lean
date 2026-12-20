module

public import MandelbrotArea.SurgeryRootFloorMovingDisk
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
# The speed of a precritical point on the disk up to the next center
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


/-- A logarithmic bound for the speed at the origin of the
parameter disk. It applies up to the next center distance. -/
public lemma disk_speed (p : 0 < R) (q : 0 < U)
    (h : AnalyticOnNhd ℂ F (ball c R))
    (e : ∀ z ∈ ball c R, F z ≠ 0 ∧ ‖F z‖ < U) :
    R*‖deriv F c‖ ≤ 1056*‖F c‖*(Real.log (U/‖F c‖)+12) := by
  have N : ∀ z ∈ ball c R, F z ≠ (U:ℂ) := by
    intro z Z y
    have L := (e z Z).2
    rw [y,Complex.norm_real,Real.norm_of_nonneg q.le] at L
    exact L.false
  obtain ⟨J,M⟩ := e c (mem_ball_self p)
  have u := norm_pos_iff.mpr J
  have d := div_pos q u
  have L : (U:ℂ) ≠ 0 := by exact_mod_cast q.ne'
  have A : dist (F c) 0 ≤ U/‖F c‖*dist (U:ℂ) 0 := by
    rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg q.le]
    exact M.le.trans (le_mul_of_one_le_left q.le ((one_le_div u).mpr M.le))
  have B : dist (U:ℂ) 0 ≤ U/‖F c‖*dist (F c) 0 := by
    rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg q.le,
      div_mul_cancel₀ _ u.ne']
  have t := Shield.speed h p (fun z Z ↦ (e z Z).1) N L d A B
  rwa [dist_zero_right] at t

public lemma disk_inside (s : c ∉ attracting) (j : 0 < n)
    (q : 0 < R) (h : Schottky.clear c R n) :
    R/(1+Contacts.gain c n) ≤ R ∧
    R/(1+Contacts.gain c n) ≤ proximity c n := by
  have p := gain_nonneg s n
  have L : R ≤ proximity c (n-1) := distance_lower (by rwa [Nat.sub_add_cancel j])
  refine ⟨div_le_self q.le (le_add_of_nonneg_right p),?_⟩
  rw [div_le_iff₀ (by positivity),Contacts.gain,add_sub_cancel,mul_div_cancel₀ _
    (proximity_pos s n).ne']
  exact L

end
end MandelbrotArea.Periods.Surgery.RootFloor
