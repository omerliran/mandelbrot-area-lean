module

public import MandelbrotArea.SurgeryRootFloorRecordDisk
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
# Consequences of a fixed spatial drop at a derivative record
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


/-- At a weighted derivative record, every fixed drop in distance to
preimages forces both an actual small return and a derivative floor. -/
public theorem record_drop (k : 1 ≤ K) (p : 0 < η) (e : η ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting → WeightedLow c K (n+1) →
      y ∈ zeros c n → (∀ i < n, ∀ z, (quad c)^[i] z = 0 → (1+η)*dist y c ≤ dist z c) →
      ‖critical n c‖^2 ≤ B*‖dyn c (n+1)‖*dist y c ∧
      1 ≤ B*scaleCost*‖dyn c (n+1)‖ := by
  obtain ⟨B,b,H⟩ := record_disk k le_rfl p e
  refine ⟨B,b,?_⟩
  intro c y n s h Y G
  have f := zeros_finite c n
  obtain ⟨x,X,U⟩ := f.toFinset.exists_min_image (fun z ↦ dist z c)
    ⟨y,f.mem_toFinset.mpr Y⟩
  have M (z) (Z : z ∈ zeros c n) : dist x c ≤ dist z c := U z (f.mem_toFinset.mpr Z)
  obtain ⟨i,l,W⟩ := f.mem_toFinset.mp X
  have o : 0 < dist x c := dist_pos.mpr fun a ↦ by
    rw [a,← critical_eq] at W
    exact LocalSize.no_zero s i W
  have F (i) (l : i < n) (z) (Z : (quad c)^[i] z = 0) :
      (1+η)*dist x c ≤ dist z c :=
    (mul_le_mul_of_nonneg_left (M _ Y) (by positivity)).trans (G i l z Z)
  have a : i = n := l.eq_or_lt.resolve_right fun m ↦ by linarith only [F i m x W,mul_pos p o]
  subst i
  have J := (H s h o M F x (by rw [mem_closedBall,one_mul])).1
  rw [Growth.deviation,W,zero_sub,norm_neg] at J
  have T := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have q := one_pos.trans_le b
  have D : ‖critical n c‖^2 ≤ B*‖dyn c (n+1)‖*dist x c := by
    rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    linarith only [mul_le_mul_of_nonneg_right J T.le,sq_pos_of_pos T]
  refine ⟨D.trans (mul_le_mul_of_nonneg_left (M _ Y) (by positivity)),?_⟩
  obtain ⟨z,Z,v⟩ := first_root s n
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos T)
  exact (one_mul _).le.trans (D.trans ((mul_le_mul_of_nonneg_left ((M z Z).trans v)
    (by positivity)).trans_eq (by ring)))

end
end MandelbrotArea.Periods.Surgery.RootFloor
