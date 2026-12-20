module

public import MandelbrotArea.SurgeryRootFloorWideSeparation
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
# The nearest terminal preimage and the incoming derivative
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

/-- The nearest root at a strict drop occurs at the final depth. -/
public lemma closest_drop (s : c ∉ attracting) (p : 1 < T)
    (Y : y ∈ zeros c n)
    (G : ∀ i < n, ∀ z, (quad c)^[i] z = 0 → T*dist y c ≤ dist z c) :
    ∃ x, (quad c)^[n] x = 0 ∧ 0 < dist x c ∧
      dist x c ≤ dist y c ∧ dist x c ≤ scaleCost*‖critical n c‖^2 ∧
      ∀ z ∈ zeros c n, dist x c ≤ dist z c := by
  have f := zeros_finite c n
  obtain ⟨x,X,U⟩ := f.toFinset.exists_min_image (fun z ↦ dist z c)
    ⟨y,f.mem_toFinset.mpr Y⟩
  have M (z) (Z : z ∈ zeros c n) : dist x c ≤ dist z c := U z (f.mem_toFinset.mpr Z)
  obtain ⟨i,l,W⟩ := f.mem_toFinset.mp X
  have o : 0 < dist x c := dist_pos.mpr fun a ↦ by
    rw [a,← critical_eq] at W
    exact LocalSize.no_zero s i W
  have a : i = n := l.eq_or_lt.resolve_right fun m ↦
    (M _ Y).not_gt ((lt_mul_of_one_lt_left (o.trans_le (M _ Y)) p).trans_le (G i m x W))
  subst i
  obtain ⟨z,Z,v⟩ := first_root s n
  exact ⟨x,W,o,M _ Y,(M z Z).trans v,M⟩

/-- A useful bound on the derivative before the terminal step,
in terms of the distance to the nearest precritical point. -/
public lemma root_input (t : 1 ≤ T) (b : 1 ≤ B)
    (h : d ≤ scaleCost*‖critical n c‖^2) (e : r^2 = B*T*d) :
    r*‖dyn c n‖ ≤ √(B*T*scaleCost)*‖dyn c (n+1)‖ := by
  have L := one_le_mul_of_one_le_of_one_le b t
  have o := one_pos.trans_le L
  have v := one_pos.trans_le scale_one
  have a : r ≤ √(B*T*scaleCost)*‖critical n c‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [e,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h o.le]
  rw [critical_step]
  exact (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans (by
    linarith only [show 0 ≤ √(B*T*scaleCost)*‖critical n c‖*‖dyn c n‖ by positivity])

end
end MandelbrotArea.Periods.Surgery.RootFloor
