module

public import MandelbrotArea.SurgeryRootFloorDropCoverage
public import MandelbrotArea.SurgeryTerminalPackingCoverage
public import MandelbrotArea.RescaleRecordContact
public import MandelbrotArea.RescaleCorners
public import MandelbrotArea.RescaleWeightedContact
public import MandelbrotArea.RescaleWeightedGain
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
# Cubic control along a chain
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


/-- Propagate cubic control along a chain in a bounded region,
with a final constant independent of the length of the chain. -/
public theorem cubic_chain (T : ℝ) (r : 0 < ε) (v : Real.exp 10 ≤ A) :
    ∃ B : ℝ, A ≤ B ∧ ∀ {f : ℂ → ℂ} {S : Set ℂ} {a x : ℂ} {b d : ℝ},
      AnalyticOnNhd ℂ f univ → 0 < b → 0 < d →
      (∀ z ∈ S, dist z a ≤ T*d) → Growth.Crossing S (Growth.step * (ε*d)) a x →
      Growth.Control f a (ε*d) b A →
      (∀ z ∈ S, ∀ y ∈ closedBall z (ε*d), CubicFloor f y (ε*d) b A) →
      Growth.Control f x (ε*d) b B := by
  obtain ⟨m,t⟩ := Contacts.capacity T (mul_pos Growth.step_pos r)
  have u := large_one v
  refine ⟨inflate A (2*m+1),inflate_start u _,?_⟩
  intro f S a x b d l p q z h y w
  rw [← mul_assoc] at h
  apply Growth.propagate (P:=fun i x ↦ Growth.Control f x (ε*d) b (inflate A i)) t q z h y
  · exact fun i _ G ↦ G.raise p (inflate_base u i)
  intro i g s j _ e F
  rw [inflate]
  exact cubic_extend l (mul_pos r q) p (v.trans (inflate_start u _)) F
    (fun _ k ↦ (w g s _ k).raise p (mul_pos r q) (inflate_start u _))
    (by rw [dist_comm,← mul_assoc];exact e)

end
end MandelbrotArea.Periods.Surgery.RootFloor
