module

public import MandelbrotArea.SurgeryRootFloorLatePeak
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
# Selecting the first precritical obstruction on a prescribed scale
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

public theorem first_near {M : ℝ}
    (v : 0 < dist c a) (h : 1 ≤ M)
    (u : ∃ z ∈ zeros c n, dist z c ≤ M*weights c k*dist c a) :
    ∃ m ≤ n, ∃ z, (quad c)^[m] z = 0 ∧
      dist z c ≤ LastDisk.width*M*weights c k*dist c a ∧
      ∃ y, Clear c m y ∧ y^2=M*weights c k*dist c a := by
  let y := Real.sqrt (M*weights c k*dist c a)
  have G := one_pos.trans_le h
  have D := weights_pos c k
  have P : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have E : y^2=M*weights c k*dist c a := Real.sq_sqrt (by positivity)
  have A : LastDisk.width*M*weights c k*dist c a=LastDisk.width*y^2 := by rw [E];ring
  let F (i : ℕ) := ∃ z, (quad c)^[i] z = 0 ∧ dist z c ≤ LastDisk.width*y^2
  obtain ⟨z,⟨j,l,e⟩,w⟩ := u
  have X : F j := ⟨z,e,w.trans (E.ge.trans (le_mul_of_one_le_left (sq_nonneg y) width_one))⟩
  have Y : ∃ i, F i := ⟨_,X⟩
  obtain ⟨x,t,d⟩ := Nat.find_spec Y
  refine ⟨_,(Nat.find_min' Y X).trans l,x,t,d.trans_eq A.symm,y,⟨P,?_⟩,E⟩
  intro i g w U
  exact lt_of_not_ge fun J ↦ Nat.find_min Y g ⟨w,U,J⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
