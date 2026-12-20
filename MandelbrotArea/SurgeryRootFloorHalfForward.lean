module

public import MandelbrotArea.SurgeryRootFloorShortPair
public import MandelbrotArea.RimReturnExteriorFrequency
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
# Exact-period depth from half the orbit at variable derivative
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open ExteriorLift.Free

/-- For a missed prefix of half the length, there is no loss in
the period and no inflation of the score from later short gaps. -/
public theorem half_forward :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 1 ≤ Φ t) ∧
      ∃ Λ : ℝ → ℝ, Depth Λ ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
       (∀ j < (n+1)/2, Φ ‖dyn c (n+1)‖ * ‖critical n c‖ < ‖critical j c‖) →
       Contacts.Deep c n (Λ ‖dyn c (n+1)‖) := by
  obtain ⟨Λ,l⟩ := ExteriorLift.Free.depth
  let Φ (y : ℝ) := pairRadius 2 (Λ y) (max 1 y)
  have T (y) : 1 ≤ Λ y := by linarith only [l.lower y]
  have t (y) : Λ y ≤ Φ y := (show Λ y ≤ 16*Λ y by linarith only [T y]).trans (le_max_right ..)
  have M : Monotone Φ := by
    intro u v e
    have d := l.mono e
    have g := zero_le_one.trans (T u)
    unfold Φ pairRadius
    gcongr
  refine ⟨Φ,M,fun y ↦ (T y).trans (t y),Λ,l,?_⟩
  intro c n s G i h
  let E := ‖dyn c (n+1)‖
  by_contra! a
  by_cases z : i < (n+1)/2
  · exact (G i z).not_ge (a.le.trans (mul_le_mul_of_nonneg_right (t E) (norm_nonneg _)))
  obtain ⟨j,m,v⟩ := short_pair_radius (T:=Λ E) (K:=max 1 E) (t:=(n+1)/2) s
    (show 0 < (2:ℕ) by decide) h (by omega) (by omega) (le_max_right ..) a.le
  exact (G j m).not_ge v

end
end MandelbrotArea.Periods.Surgery.RootFloor
